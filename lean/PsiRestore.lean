import PsiForward

namespace P32.Bijection
open Forest Tree Correction

/-- Valid B-tree, including the largest letter t. -/
structure Target (t : Nat) (b : Tree) : Prop where
  valid : Valid [b]
  sentinel : t ∈ labels [b]
  upper : ∀ x ∈ labels [b], x ≤ t

theorem Psi.target {t w b} (h : Psi t w b) : Target t b := by
  have p := h.spec.perm
  refine ⟨h.spec.valid,p.mem_iff.mpr (by simp),?_⟩
  intro x hx
  rcases List.mem_append.mp (p.mem_iff.mp hx) with a|a
  · exact Nat.le_of_lt (h.good.lt _ a)
  · exact Nat.le_of_eq (List.mem_singleton.mp a)

/-- Inverse correction on the part preceding the final branch. Its alphabet is
read off the forest, not supplied as a second input. -/
def restore (t : Nat) (c : Forest) : Tree :=
  match ord (labels c) with
  | [] => node t []
  | p::xs => node p (reverseTransport (xs ++ [t]) (p::xs) c)

theorem restore_turn {t w b} (h : Psi t w b) : restore t (turn t w b) = b := by
  have hs := h.spec
  obtain ⟨vc,back⟩ := turn_spec h.good hs
  have so := ord_eq vc.valid.distinct (ord_sorted h.good.nd)
    ((ord_perm w).trans vc.perm.symm)
  unfold restore
  rw [so]
  cases b with
  | node p f =>
    by_cases nw : w = []
    · subst w
      have eb := h.unique (Psi.empty (t := t)) rfl
      simpa [ord] using eb.symm
    obtain ⟨xs,e,_⟩ := nonempty_node h.good hs nw
    rw [e]
    rw [e,src,child] at back
    exact congrArg (node p) back

theorem Psi.inverse_unique {t w b} (p : Psi t w b) {w' b'} (q : Psi t w' b') (eq : b = b') :
    w = w' := by
  induction p generalizing w' b' with
  | empty =>
    cases q with
    | empty => rfl
    | step => simp at eq
  | step _ _ pl pr ihl ihr =>
    cases q with
    | empty => simp at eq
    | step _ _ ql qr =>
      obtain ⟨em,ec⟩ := Tree.node.inj eq
      obtain ⟨ect,ea⟩ := List.append_inj' ec rfl
      have eb := (restore_turn pr).symm.trans ((congrArg (restore t) ect).trans (restore_turn qr))
      rw [em,ihl ql (List.cons.inj ea).1,ihr qr eb]

theorem restore_spec {t : Nat} {c : Forest} (v : Valid c)
    (lt : ∀ x ∈ labels c, x < t) :
    Target t (restore t c) ∧ (labels [restore t c]).Perm (labels c ++ [t]) ∧
      transport (src t (ord (labels c))) (ord (labels c)) (child (restore t c)) = c := by
  have perm := ord_perm (labels c)
  have sr := ord_sorted v.distinct
  have s : (ord (labels c) ++ [t]).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨sr,by simp,?_⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact lt x (perm.mem_iff.mp hx)
  unfold restore
  cases e : ord (labels c) with
  | nil =>
    rw [e] at perm
    have nil : c = [] := by
      cases c with
      | nil => rfl
      | cons a r => cases a; simp [labels_cons] at perm
    subst c
    refine ⟨Psi.empty.target,?_,?_⟩
    · simp [labels,contents]
    · simp [transport,decode]
  | cons p xs =>
    rw [e] at perm sr
    rw [e,List.cons_append] at s
    obtain ⟨lo,ss⟩ := List.pairwise_cons.mp s
    obtain ⟨_,vf,pf,back⟩ := reverse_spec ss sr (by simp) v perm.symm
    have high : above p (reverseTransport (xs ++ [t]) (p::xs) c) :=
      fun x hx ↦ lo x (pf.mem_iff.mp hx)
    have va := (valid_node_iff _ _).mpr ⟨high,vf⟩
    have pe : (labels [node p (reverseTransport (xs ++ [t]) (p::xs) c)]).Perm
        (labels c ++ [t]) := by
      rw [labels_node]
      exact (pf.cons p).trans (perm.append_right [t])
    refine ⟨⟨va,pe.mem_iff.mpr (by simp),?_⟩,pe,back⟩
    intro x hx
    rcases List.mem_append.mp (pe.mem_iff.mp hx) with h|h
    · exact Nat.le_of_lt (lt x h)
    · exact Nat.le_of_eq (List.mem_singleton.mp h)

theorem turn_restore {t c w} (v : Valid c) (lt : ∀ x ∈ labels c, x < t)
    (p : Psi t w (restore t c)) : turn t w (restore t c) = c := by
  obtain ⟨_,perm,back⟩ := restore_spec v lt
  have pw := (List.perm_append_right_iff [t]).mp (perm.symm.trans p.spec.perm)
  have eo := ord_eq p.good.nd (ord_sorted v.distinct) ((ord_perm _).trans pw)
  unfold turn
  rw [eo,back]

end P32.Bijection
