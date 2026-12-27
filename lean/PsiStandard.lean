import PsiInverse
import Relabel

namespace P32.Bijection
open Forest Tree Correction

/-- Actual-alphabet forest F, without the least root. -/
def Image (t : Nat) (w : List Nat) (f : Forest) : Prop := ∃ p, Psi t w (node p f)

theorem image_exists_unique {t w} (h : Good t w) :
    ∃ f, Image t w f ∧ ∀ f', Image t w f' → f' = f := by
  obtain ⟨b,p⟩ := exists_psi h
  cases b with
  | node a f =>
    refine ⟨f,⟨a,p⟩,?_⟩
    rintro f' ⟨a',q⟩
    exact (Tree.node.inj (q.unique p rfl)).2

theorem Image.spec {t w f} (h : Image t w f) :
    Valid f ∧ (labels f).Perm (src t (ord w)) ∧ f.length = k w ∧
      ∀ x, x ∈ leaves f ↔ (w ≠ [] ∧ x = t) ∨ Top w x := by
  obtain ⟨p,h⟩ := h
  by_cases ne : w = []
  · subst w
    have e := Tree.node.inj (h.unique (Psi.empty (t := t)) rfl)
    rw [e.2]
    refine ⟨valid_empty,by simp [src,ord,labels,contents],by simp [k],?_⟩
    intro x
    have no : ¬ Top [] x := fun h ↦ by simpa using h.mem
    simp [no,leaves,contents]
  obtain ⟨xs,e,v,perm,count,leaf,_⟩ := h.sorted_spec ne
  rw [e,src]
  exact ⟨v,perm,count,fun x ↦ by simpa [ne] using leaf x⟩

theorem image_onto {t : Nat} {xs : List Nat} {f : Forest}
    (so : (xs ++ [t]).Pairwise (· < ·)) (v : Valid f)
    (perm : (labels f).Perm (src t xs)) :
    ∃ w, w.Perm xs ∧ Image t w f ∧ ∀ w', w'.Perm xs → Image t w' f → w' = w := by
  have nd : xs.Nodup := (List.pairwise_append.mp so).1.imp (fun h ↦ Nat.ne_of_lt h)
  cases xs with
  | nil =>
    cases f with
    | nil =>
      refine ⟨[],.refl _,⟨t,.empty⟩,?_⟩
      intro w h _
      simpa using h
    | cons a r => cases a; simp [src,labels_cons] at perm
  | cons p xs =>
    rw [List.cons_append,List.pairwise_cons] at so
    rw [src] at perm
    have hi : above p f := fun x hx ↦ so.1 x (perm.mem_iff.mp hx)
    have allp : (labels [node p f]).Perm ((p :: xs) ++ [t]) := by
      rw [labels_node]
      exact perm.cons p
    have upper : ∀ x ∈ labels [node p f], x ≤ t := by
      intro x hx
      rcases List.mem_cons.mp (allp.mem_iff.mp hx) with rfl|hx'
      · exact Nat.le_of_lt (so.1 t (by simp))
      · rcases List.mem_append.mp hx' with hx'|ht
        · exact Nat.le_of_lt ((List.pairwise_append.mp so.2).2.2 x hx' t (by simp))
        · exact Nat.le_of_eq (List.mem_singleton.mp ht)
    have target : Target t (node p f) :=
      ⟨(valid_node_iff _ _).mpr ⟨hi,v⟩,allp.mem_iff.mpr (by simp),upper⟩
    obtain ⟨w,pw⟩ := exists_word target
    refine ⟨w,(List.perm_append_right_iff _).mp (pw.spec.perm.symm.trans allp),⟨p,pw⟩,?_⟩
    rintro w' hw' ⟨q,pw'⟩
    have non : w' ≠ [] := by intro e; simp [e] at hw'
    obtain ⟨ys,ey,_⟩ := pw'.sorted_spec non
    have s : (p :: xs).Pairwise (· < ·) := by
      rw [List.pairwise_cons]
      exact ⟨fun x hx ↦ so.1 x (List.mem_append_left _ hx),(List.pairwise_append.mp so.2).1⟩
    rw [ord_eq pw'.good.nd s hw'.symm] at ey
    have ep := (List.cons.inj ey).1
    subst q
    exact pw'.inverse_unique pw rfl

/-- Standard tree labels are one smaller than their actual labels. The singleton root
of B is actual label 1, including the empty word where it is also the sentinel. -/
def Corresponds (n : Nat) (w : List Nat) (f : Forest) : Prop :=
  Psi (n+1) w (node 1 (relabel Nat.succ f)) ∧ w.Perm (List.range' 1 n)

theorem shifted_range (n : Nat) :
    (List.range' 1 n).map Nat.succ = List.range' 2 n := by
  have e : Nat.succ = (fun x : Nat ↦ 1 + x) := by funext x; omega
  rw [e,List.map_add_range']

theorem callan_perm_iff {n : Nat} {f : Forest} (v : Valid f) :
    Callan n f ↔ (labels f).Perm (List.range' 1 n) := by
  rw [List.perm_ext_iff_of_nodup v.distinct (List.nodup_range' 1)]
  constructor
  · intro hc x
    rw [hc.alphabet,List.mem_range'_1]; omega
  · intro h
    refine ⟨v,?_⟩
    intro x
    rw [h,List.mem_range'_1]; omega

theorem standard_word {w : List Nat} {n : Nat} (p : w.Perm (List.range' 1 n))
    (ok : ¬ Bad w) : Good (n+1) w := by
  refine ⟨p.symm.nodup (List.nodup_range' 1),?_,ok⟩
  intro x hx
  have := List.mem_range'_1.mp (p.mem_iff.mp hx)
  omega

theorem standard_perm (n : Nat) :
    ((List.range' 1 n) ++ [n+1]) = 1 :: List.range' 2 n := by
  have e := List.range'_concat (step := 1) (s := 1) (n := n)
  rw [List.range'_succ] at e
  simpa [Nat.add_comm] using e.symm

theorem standard_tree {n : Nat} {f : Forest} (v : Callan n f) :
    Target (n+1) (node 1 (relabel Nat.succ f)) ∧
      (labels [node 1 (relabel Nat.succ f)]).Perm (List.range' 1 n ++ [n+1]) := by
  have p := ((callan_perm_iff v.valid).mp v).map Nat.succ
  rw [shifted_range] at p
  have pe : (labels [node 1 (relabel Nat.succ f)]).Perm (List.range' 1 n ++ [n+1]) := by
    rw [labels_node,labels_relabel,standard_perm]
    exact p.cons _
  refine ⟨⟨(valid_node_iff _ _).mpr ⟨above_succ v.positive,
    valid_relabel v.valid (strict_succ _)⟩,pe.mem_iff.mpr (by simp),?_⟩,pe⟩
  intro x hx
  rcases List.mem_append.mp (pe.mem_iff.mp hx) with a|a
  · have := List.mem_range'_1.mp a
    omega
  · exact Nat.le_of_eq (List.mem_singleton.mp a)

theorem standard_inverse {n : Nat} {f : Forest} (v : Callan n f) :
    ∃ w, Corresponds n w f ∧ ¬ Bad w ∧ ∀ w', Corresponds n w' f → w' = w := by
  obtain ⟨g,pe⟩ := standard_tree v
  obtain ⟨w,h⟩ := exists_word g
  have perm := (List.perm_append_right_iff _).mp (h.spec.perm.symm.trans pe)
  exact ⟨w,⟨h,perm⟩,h.good.ok,fun _ e ↦ e.1.inverse_unique h rfl⟩

theorem standard_forward {n : Nat} {w : List Nat} (p : w.Perm (List.range' 1 n))
    (ok : ¬ Bad w) :
    ∃ f, Corresponds n w f ∧ Callan n f ∧ ∀ f', Corresponds n w f' → f' = f := by
  obtain ⟨b,h⟩ := exists_psi (standard_word p ok)
  cases b with
  | node m g =>
    have perm := h.spec.perm.trans (p.append_right [n+1])
    rw [labels_node, standard_perm] at perm
    obtain ⟨hi,v⟩ := (valid_node_iff _ _).mp h.spec.valid
    have hm : m = 1 := by
      rcases List.mem_cons.mp (perm.mem_iff.mpr (List.mem_cons_self (a := 1))) with e|he
      · exact e.symm
      have lt := hi 1 he
      rcases List.mem_cons.mp (perm.mem_iff.mp (List.mem_cons_self (a := m))) with e|he'
      · exact e
      have := List.mem_range'_1.mp he'
      omega
    subst m
    let f := relabel Nat.pred g
    have eq : relabel Nat.succ f = g := by
      apply relabel_inverse_on
      intro x hx
      have := hi x hx
      exact Nat.succ_pred_eq_of_pos (by omega)
    have strict : StrictOn Nat.pred g := by
      intro x hx y _ hxy
      have := hi x hx
      simp only [Nat.pred_eq_sub_one]
      omega
    have vf : Valid f := valid_relabel v strict
    have pf := perm.cons_inv.map Nat.pred
    rw [← shifted_range,List.map_map] at pf
    have norm : Nat.pred ∘ Nat.succ = id := rfl
    rw [norm,List.map_id] at pf
    have callan : Callan n f := by
      apply (callan_perm_iff vf).mpr
      rw [show f = _ from rfl, labels_relabel]
      exact pf
    refine ⟨f,⟨by rw [eq]; exact h,p⟩,callan,?_⟩
    intro f' hf'
    have e := (Tree.node.inj (hf'.1.unique h rfl)).2
    unfold f
    rw [← e]
    exact (relabel_inverse_on (fun x _ ↦ Nat.pred_succ x)).symm

end P32.Bijection
