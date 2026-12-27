import Align
import Relabel
import PsiForward
namespace P32.Bijection
open Forest Tree Correction

theorem encode_up {xs : List Nat} {f : Forest} (sort : xs.Pairwise (· < ·))
    (vf : Valid f) (pf : (labels f).Perm xs) :
    encode (xs.map Nat.succ) (relabel Nat.succ f) = encode xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lo,so⟩ := List.pairwise_cons.mp sort
    have least : leastLabel x f := by
      refine ⟨pf.mem_iff.mpr (by simp),fun y hy => ?_⟩
      rcases List.mem_cons.mp (pf.mem_iff.mp hy) with rfl|h
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (lo _ h)
    obtain ⟨g,k,vg,hi,i⟩ := exists_insertion vf least
    have pg := ((perm_step i).symm.trans pf).cons_inv
    have i' : Insertion (x+1) k (relabel Nat.succ g) (relabel Nat.succ f) := by
      rw [← i.spec.2,relabel_grow _ i.spec.1]
      exact grow_insertion _ (by rw [relabel_length]; exact i.spec.1)
    have h' : above (x+1) (relabel Nat.succ g) := by
      intro y hy
      rw [labels_relabel] at hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact Nat.succ_lt_succ (hi z hz)
    rw [List.map_cons,encode_edge _ i' h',encode_edge _ i hi,relabel_length,ih so vg pg]

theorem sorted_up {xs : List Nat} (s : xs.Pairwise (· < ·)) :
    (xs.map Nat.succ).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact s.imp Nat.succ_lt_succ

theorem transport_up {xs ys : List Nat} {f : Forest}
    (sx : xs.Pairwise (· < ·)) (sy : ys.Pairwise (· < ·)) (eq : xs.length = ys.length)
    (vf : Valid f) (pf : (labels f).Perm xs) :
    transport (xs.map Nat.succ) (ys.map Nat.succ) (relabel Nat.succ f) =
      relabel Nat.succ (transport xs ys f) := by
  obtain ⟨len,ok,_⟩ := encode_spec sx vf pf
  obtain ⟨_,vg,pg,back⟩ := decode_spec sy ((length_correct _).trans (len.trans eq))
    ((correct_fits _ _).mpr ok)
  have up := encode_up sy vg pg
  have go := (encode_spec (sorted_up sy) (valid_relabel vg (strict_succ _))
    (by rw [labels_relabel]; exact pg.map _)).2.2
  rw [up,back] at go
  unfold transport
  rw [encode_up sx vf pf]
  exact go

def up : Tree → Tree
  | node x f => node (x+1) (relabel Nat.succ f)

theorem Good.up {t w} (v : Good t w) : Good (t+1) (w.map Nat.succ) := by
  refine ⟨by simpa [List.Nodup,List.pairwise_map] using v.nd,?_,fun h => v.ok ((bad_succ_iff w).mp h)⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact Nat.succ_lt_succ (v.lt y hy)

theorem ord_up {t w} (v : Good t w) :
    ord (w.map Nat.succ) = (ord w).map Nat.succ :=
  ord_eq v.up.nd (sorted_up (ord_sorted v.nd)) ((ord_perm w).map _)

theorem turn_up {t w b} (h : Psi t w b) :
    turn (t+1) (w.map Nat.succ) (up b) = relabel Nat.succ (turn t w b) := by
  cases b with
  | node m f =>
    by_cases ne : w = []
    · subst w
      have eq := (ord_perm []).eq_nil
      simp [turn,eq,src,transport,decode,relabel]
    obtain ⟨xs,oe,vf,pf,_⟩ := h.sorted_spec ne
    have s := h.good.sorted
    rw [oe,List.cons_append] at s
    have s1 : ((m::xs) ++ [t]).Pairwise (· < ·) := s
    have step := transport_up (List.pairwise_cons.mp s).2 (List.pairwise_append.mp s1).1
      (by simp) vf pf
    simp only [turn,ord_up h.good,oe,up,child,src,List.map_cons]
    simpa only [List.map_append,List.map_cons,List.map_nil] using step

theorem Psi.up_impl {t w b} (h : Psi t w b) : Psi (t+1) (w.map Nat.succ) (up b) := by
  induction h with
  | empty => simpa [up,relabel] using (Psi.empty (t := t+1))
  | @step u v m a b hw lo l r ihl ihr =>
    have hv := hw.up
    simp only [List.map_append,List.map_cons,List.map_nil] at hv ⊢
    have low : ∀ z ∈ u.map Nat.succ ++ v.map Nat.succ, m+1 < z := by
      rw [← List.map_append]
      intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact Nat.succ_lt_succ (lo y hy)
    have hh := Psi.step hv low ihl ihr
    rw [turn_up r] at hh
    cases a
    simpa only [up,relabel_append,relabel] using hh

theorem turn_min {x t w b} (v : Good t (x::w)) (lo : ∀ z ∈ w, x < z) (h : Psi t w b) :
    turn t (x::w) (node x (turn t w b ++ [node t []])) = node x [] :: turn t w b := by
  have so : (x::ord w).Pairwise (· < ·) := List.pairwise_cons.mpr
    ⟨fun y hy => lo y ((ord_perm w).mem_iff.mp hy),ord_sorted h.good.nd⟩
  have oe := ord_eq v.nd so ((ord_perm w).cons x)
  have spec := turn_spec h.good h.spec
  rw [turn,oe,src,child]
  exact first_branch x h.good.sorted spec.1.valid (spec.1.perm.trans (ord_perm w).symm)

theorem leaf_nonempty {t : Nat} {u v : List Nat} {a b : Tree}
    (low : ∀ z ∈ u ++ v, 1 < z) (hl : Psi t u a) (hr : Psi t v b)
    (val : Good (t+1) (insertE (u ++ [1] ++ v))) :
    Psi (t+1) (insertE (u ++ [1] ++ v))
      (node 1 (node 2 [] :: relabel Nat.succ (turn t v b ++ [a]))) := by
  have no : 1 ∉ u := fun h => Nat.lt_irrefl _ (low _ (List.mem_append_left _ h))
  rw [insertE_split _ _ no] at val ⊢
  have less : ∀ z ∈ u.map Nat.succ ++ v.map Nat.succ, 2 < z := by
    rw [← List.map_append]
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact Nat.succ_lt_succ (low y hy)
  have outer : ∀ z ∈ u.map Nat.succ ++ 2 :: v.map Nat.succ, 1 < z := by
    intro z hz
    simp only [List.mem_append,List.mem_cons] at hz
    rcases hz with h | rfl | h
    · exact Nat.lt_trans (by decide : 1 < 2) (less z (List.mem_append_left _ h))
    · decide
    · exact Nat.lt_trans (by decide : 1 < 2) (less z (List.mem_append_right _ h))
  have inner : ∀ z ∈ v.map Nat.succ, 2 < z := fun z hz => less z (List.mem_append_right _ hz)
  have vg := (val.split outer).2.1
  have h2 := Psi.step (u:=[]) (v:=v.map Nat.succ) (m:=2) vg inner Psi.empty hr.up_impl
  have hh := Psi.step val outer hl.up_impl h2
  rw [turn_min vg inner hr.up_impl,turn_up hr] at hh
  cases a
  simpa only [up,relabel_append,relabel,List.cons_append] using hh

theorem leaf_conjugacy {t w f} (h : Psi t w (node 1 f))
    (val : Good (t+1) (insertE w)) :
    Psi (t+1) (insertE w) (node 1 (node 2 [] :: relabel Nat.succ f)) := by
  cases h with
  | empty =>
    have hh := Psi.step (u:=[]) (v:=[]) (m:=1) val (by simp) Psi.empty Psi.empty
    simpa [insertE,turn,(ord_perm []).eq_nil,transport,src,decode,relabel] using hh
  | step hw lo l r => exact leaf_nonempty lo l r val
end P32.Bijection
