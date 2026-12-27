import Edge
import BranchBridge
import Multiplicity
import Filters

namespace P32
open Forest Tree Bijection Word Result

/-- The word and the tree in Definition 5, with the branch-based correction. -/
def OriginalPair (n : Nat) (w : List Nat) (f : Forest) : Prop :=
  w.Perm (List.range' 1 n) ∧ Original (n+1) w (node 1 (relabel Nat.succ f))

theorem pair_iff {n w f} : OriginalPair n w f ↔ Corresponds n w f :=
  ⟨fun h => ⟨psi_iff_original.mpr h.2,h.1⟩,fun h => ⟨h.2,psi_iff_original.mp h.1⟩⟩

/-- The entire statement. A segment key is one-based in both arguments. -/
def Canonical : Prop :=
  (∀ (n : Nat) (w : List Nat), w.Perm (List.range' 1 n) →
    (¬ ∃ (l b c r : List Nat) (x y z t : Nat),
      w = l ++ [x,y] ++ b ++ [z] ++ c ++ [t] ++ r ∧ z < x ∧ x < y ∧ y < t) →
    (∃ f, OriginalPair n w f ∧ Callan n f ∧ (∀ f', OriginalPair n w f' → f' = f) ∧
      ∀ e : Word.Key, (e = .E ∨ ∃ i j, e = Word.Key.segment i j ∧ 1 ≤ j ∧ j ≤ k w ∧ 1 ≤ i ∧ i ≤ k w - j + 1) →
      ∃ v, OriginalPair (n+1) v (growOne (Result.key e) f) ∧ ¬ Bad v ∧
        forward w e = some v ∧ inverse v = some (w,e) ∧
        (∀ u, OriginalPair (n+1) u (growOne (Result.key e) f) → u = v) ∧
        ∀ v', accepts w e v' = true → v' = v) ∧
    (keys w).Nodup ∧ ((keys w).map (forward w)).Nodup ∧ (children w).Nodup ∧
    (∀ i, 1 ≤ i → i ≤ k w → ((children w).map k).count i = i) ∧
    ((children w).map k).count (k w + 1) = 1 ∧
    (∀ v, v ∈ children w ∧ k v = k w + 1 ↔ v = insertE w)) ∧
  (∀ (n : Nat) (v : List Nat), v.Perm (List.range' 1 (n+1)) → ¬ Bad v →
    ∃ w e, w.Perm (List.range' 1 n) ∧ ¬ Bad w ∧ legal w e = true ∧
      inverse v = some (w,e) ∧ forward w e = some v ∧
      ∀ w' e', accepts w' e' v = true → (w',e') = (w,e)) ∧
  (inverse [] = none ∧ keys [] = [.E] ∧ forward [] .E = some [1])

theorem word_rule : Canonical := by
  refine ⟨?_, fun _ _ p h => direct_parent p h, empty_cases⟩
  intro n w p h
  obtain ⟨f,pf,cf,un⟩ := standard_forward p h
  obtain ⟨d,_,e,_,x,y,z,t⟩ := forward_distribution p h
  refine ⟨⟨f,pair_iff.mpr pf,cf,fun g h' => un g (pair_iff.mp h'),?_⟩,d,e,x,y,z,t⟩
  intro key hk
  have leg : legal w key = true := by
    rcases hk with rfl|⟨i,j,rfl,_,_,_,_⟩
    · rfl
    · simp only [legal,decide_eq_true_eq]
      omega
  obtain ⟨v,_,ok,l,r,act,only⟩ := direct_growth p h leg
  have q := act f pf
  refine ⟨v,pair_iff.mpr q,ok,l,r,?_,only⟩
  intro u hu
  exact (pair_iff.mp hu).1.inverse_unique q.1 rfl

end P32
