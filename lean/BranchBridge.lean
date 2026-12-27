import BranchRank
import PsiLabel

/- No encoded trees occur in the definition of Original. Its right factor uses
the ordered-forest recursion of Definition 3 with the actual-alphabet convention. -/
namespace P32.Bijection
open Forest Tree Correction

inductive RightFactor (t : Nat) : List Nat → Tree → Forest → Prop where
  | empty : RightFactor t [] (node t []) []
  | nonempty {p xs w f c} (e : ord w = p::xs) (change : Theta p xs t f c) :
    RightFactor t w (node p f) c

inductive Original (t : Nat) : List Nat → Tree → Prop where
  | empty : Original t [] (node t [])
  | step {u v : List Nat} {m : Nat} {a b : Tree} {c : Forest}
      (valid : Good t (u ++ [m] ++ v)) (least : ∀ x ∈ u ++ v, m < x)
      (l : Original t u a) (r : Original t v b) (change : RightFactor t v b c) :
      Original t (u ++ [m] ++ v) (node m (c ++ [a]))

theorem Psi.rightFactor {t w b} (p : Psi t w b) : RightFactor t w b (turn t w b) := by
  cases b with
  | node m f =>
    by_cases ne : w = []
    · subst w
      have eq := p.unique (Psi.empty (t := t)) rfl
      rw [eq]
      have nil : turn t [] (node t []) = [] := by simp [turn,ord,transport,decode]
      rw [nil]
      exact .empty
    obtain ⟨xs,e,vf,pf,_⟩ := p.sorted_spec ne
    have s := p.good.sorted
    rw [e,List.cons_append] at s
    rw [turn,e,src,child]
    exact .nonempty e (transport_theta s vf pf)

theorem RightFactor.eq_turn {t w b c} (change : RightFactor t w b c) (p : Psi t w b) :
    turn t w b = c := by
  cases change with
  | empty => simp [turn,ord,transport,decode]
  | @nonempty m xs w f c e th =>
    have im := Image.spec (show Image t w f from ⟨m,p⟩)
    have pf := im.2.1
    have s := p.good.sorted
    rw [e,List.cons_append] at s
    rw [e,src] at pf
    rw [turn,e,src,child]
    exact th.eq_transport s im.1 pf

theorem psi_iff_original {t w b} : Psi t w b ↔ Original t w b := by
  constructor
  · intro h
    induction h with
    | empty => exact .empty
    | step valid least l r ihl ihr => exact .step valid least ihl ihr r.rightFactor
  · intro h
    induction h with
    | empty => exact .empty
    | step valid least l r ch ihl ihr =>
      rw [← ch.eq_turn ihr]
      exact .step valid least ihl ihr

theorem original_onto {t b} (g : Target t b) :
    ∃ w, Original t w b ∧ Good t w ∧ ∀ w', Original t w' b → w' = w := by
  obtain ⟨w,p⟩ := exists_word g
  exact ⟨w,psi_iff_original.mp p,p.good,
    fun _ h ↦ (psi_iff_original.mpr h).inverse_unique p rfl⟩

theorem original_forward {t w} (h : Good t w) :
    ∃ b, Original t w b ∧ BSpec t w b ∧ ∀ b', Original t w b' → b' = b := by
  obtain ⟨b,p⟩ := exists_psi h
  exact ⟨b,psi_iff_original.mp p,p.spec,fun _ h ↦ (psi_iff_original.mpr h).unique p rfl⟩

end P32.Bijection

namespace P32.Correction
open Forest Tree

/-- On a legal invocation of (iii) the extra hypotheses of rank_third_branch
follow from the recursive output alphabet. -/
theorem rank_third_of_theta {v x t : Nat} {xs : List Nat} {f l p c r : Forest} {z y : Tree}
    (s : (v :: x :: (xs ++ [t])).Pairwise (· < ·))
    (vf : Valid f) (pf : (labels f).Perm (xs ++ [t]))
    (sm : Theta x xs t f (l ++ node x (c ++ [y]) :: r))
    (swap : node x [] :: l = p ++ [z]) :
    invCase v (x::xs) (p ++ node v (z :: c) :: y :: r) = .third := by
  obtain ⟨lo,sx⟩ := List.pairwise_cons.mp s
  have sy := (List.pairwise_append.mp
    (show ((x::xs) ++ [t]).Pairwise (· < ·) from sx)).1
  have perm := (transport_spec (List.pairwise_cons.mp sx).2 sy (by simp) vf pf).2.2.1
  rw [sm.eq_transport sx vf pf] at perm
  exact rank_third_branch swap (lo x (by simp))
    (fun q hq ↦ lo q (List.mem_append_left [t] (perm.mem_iff.mp hq)))

/-- The original test is whether the maximum is attached to the root.
Validity forces it to be a leaf in the last slot. -/
theorem rightParent_none_iff_root {xs : List Nat} {t : Nat} {f : Forest}
    (s : (xs ++ [t]).Pairwise (· < ·)) (vf : Valid f) (pf : (labels f).Perm (xs ++ [t])) :
    rightParent f = none ↔ t ∈ roots f := by
  rw [rightParent_none_iff s vf pf]
  constructor
  · rintro ⟨a,rfl⟩
    simp [roots_append,roots_cons]
  · intro h
    obtain ⟨⟨p,c⟩,hm,eq⟩ := List.mem_map.mp h
    change p = t at eq
    subst p
    obtain ⟨a,r,ef⟩ := List.mem_iff_append.mp hm
    subst f
    have mx : ∀ x ∈ labels (a ++ node t c :: r), x ≤ t := by
      intro x hx
      rcases List.mem_append.mp (pf.mem_iff.mp hx) with h|h
      · exact Nat.le_of_lt ((List.pairwise_append.mp s).2.2 x h t (by simp))
      · exact Nat.le_of_eq (List.mem_singleton.mp h)
    have inc := (increasing_append _ _).mp vf.inc
    have high := inc.2
    rw [Increasing] at high
    have nilc : c = [] := by
      cases c with
      | nil => rfl
      | cons u rest =>
        cases u with
        | node q d =>
          have lt : t < q := high.1 (q,d.length) (by simp [contents])
          have le := mx q (by simp [labels_append,labels_cons])
          omega
    subst c
    have nilr : r = [] := by
      apply Classical.byContradiction
      intro ne
      obtain ⟨q,hq⟩ := exists_leaf r ne
      have ord := (List.pairwise_append.mp
        (show (leaves a ++ leaves (node t []::r)).Pairwise (· < ·) by
          rw [←leaves_append]; exact vf.ordered)).2.1
      rw [leaves_cons,if_pos rfl,List.pairwise_cons] at ord
      have lt := ord.1 q hq
      have le := mx q (by
        rw [labels_append,labels_cons]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (Bijection.leaf_label hq))))
      omega
    subst r
    exact ⟨a,rfl⟩

end P32.Correction
