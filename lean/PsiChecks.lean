import PsiStandard

namespace P32.Bijection
open Forest Tree Correction

theorem ord_length (w : List Nat) : (ord w).length = w.length := (ord_perm w).length_eq

theorem src_sorted {t w} (v : Good t w) :
    (src t (ord w)).Pairwise (· < ·) ∧ (src t (ord w)).length = (ord w).length := by
  have s := v.sorted
  cases e : ord w with
  | nil => simp [src]
  | cons p xs =>
    rw [e,List.cons_append] at s
    exact ⟨(List.pairwise_cons.mp s).2,by simp [src]⟩

/-- B to C under increasing internal-label order. -/
theorem Psi.transport_pairs {t w b} (h : Psi t w b) :
    pairs (encode (ord w) (turn t w b)) =
      pairs (encode (src t (ord w)) (child b)) := by
  cases b with
  | node p f =>
    have spec := Image.spec (show Image t w f from ⟨p,h⟩)
    obtain ⟨s,eq⟩ := src_sorted h.good
    exact (transport_spec s (ord_sorted h.good.nd) eq spec.1 spec.2.1).2.2.2.1

theorem correct_small {c : Code} {n : Nat} (hc : fits c n) (small : c.length ≤ 2) :
    correct c = c := by
  cases c with
  | nil => rfl
  | cons e c =>
    cases c with
    | nil => cases e <;> simp [correct,push]
    | cons d tail =>
      have ht : tail = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at small; omega)
      subst tail
      cases e with
      | leaf =>
        cases d with
        | leaf => rfl
        | block a d r => simp [fits] at hc
      | block a d r =>
        cases d' : (r : Nat) with
        | zero => cases ‹Entry› <;> simp [correct,push]
        | succ r' =>
          subst r
          cases ‹Entry› <;> simp [fits] at hc <;> omega

/-- Without the correction, the forest shape is retained and the sorted
source alphabet is replaced by the sorted destination alphabet. -/
def plainTurn (t : Nat) (w : List Nat) (b : Tree) :=
  decode (ord w) (encode (src t (ord w)) (child b))

theorem Psi.turn_small {t w b} (h : Psi t w b) (small : w.length ≤ 2) :
    turn t w b = plainTurn t w b := by
  have spec : Valid (child b) ∧ (labels (child b)).Perm (src t (ord w)) := by
    cases b with
    | node p f =>
      have s := Image.spec (show Image t w f from ⟨p,h⟩)
      exact ⟨s.1,s.2.1⟩
  obtain ⟨s,e⟩ := src_sorted h.good
  obtain ⟨l,hc,_⟩ := encode_spec s spec.1 spec.2
  have eq := correct_small hc (by rw [l,e,ord_length]; exact small)
  rw [turn,transport,eq,plainTurn]

inductive Gamma (t : Nat) : List Nat → Tree → Prop where
  | empty : Gamma t [] (node t [])
  | step {u v : List Nat} {m : Nat} {a b : Tree}
      (valid : Good t (u ++ [m] ++ v)) (least : ∀ x ∈ u ++ v, m < x)
      (l : Gamma t u a) (r : Gamma t v b) :
      Gamma t (u ++ [m] ++ v) (node m (plainTurn t v b ++ [a]))

theorem Psi.initial {t w b} (h : Psi t w b) (small : w.length ≤ 3) : Gamma t w b := by
  induction h with
  | empty => exact .empty
  | step valid lo l r ihl ihr =>
    simp only [List.length_append,List.length_cons,List.length_nil] at small
    rw [r.turn_small (by omega)]
    exact .step valid lo (ihl (by omega)) (ihr (by omega))

theorem Corresponds.spec {n w f} (h : Corresponds n w f) :
    Callan n f ∧ ¬ Bad w ∧ f.length = k w ∧
      ∀ x, x ∈ leaves f ↔ (w ≠ [] ∧ x = n) ∨ Top w (x+1) := by
  obtain ⟨g,_,cg,uniq⟩ := standard_forward h.2 h.1.good.ok
  have callan : Callan n f := by rw [uniq f h]; exact cg
  have im := Image.spec (show Image (n+1) w (relabel Nat.succ f) from ⟨1,h.1⟩)
  refine ⟨callan,h.1.good.ok,(relabel_length _ _).symm.trans im.2.2.1,?_⟩
  intro x
  have spec := im.2.2.2 (x+1)
  rw [leaves_relabel] at spec
  simpa using spec

end P32.Bijection
