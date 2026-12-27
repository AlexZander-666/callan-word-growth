import P32

/- Standalone type checks for the original domain and legal operation range. -/
namespace P32
open Word Bijection Result

example (n : Nat) (w : List Nat) (e : Word.Key)
    (p : List.Perm w (List.range' 1 n))
    (a : ¬ ∃ (l b c r : List Nat) (x y z t : Nat),
      w = l ++ [x,y] ++ b ++ [z] ++ c ++ [t] ++ r ∧ z < x ∧ x < y ∧ y < t)
    (h : e = .E ∨ ∃ i j, e = .segment i j ∧ 1 ≤ j ∧ j ≤ k w ∧ 1 ≤ i ∧ i ≤ k w - j + 1) :
    ∃ v, List.Perm v (List.range' 1 (n+1)) ∧ ¬ Bad v ∧ forward w e = some v ∧
      inverse v = some (w,e) ∧
      (∀ f, Corresponds n w f → Corresponds (n+1) v (Forest.growOne (Result.key e) f)) ∧
      ∀ v', accepts w e v' = true → v' = v := by
  apply direct_growth p a
  rcases h with rfl|⟨i,j,rfl,h₁,h₂,h₃,h₄⟩
  · rfl
  · simp only [legal,decide_eq_true_eq]
    omega

example (n : Nat) (v : List Nat) (p : List.Perm v (List.range' 1 (n+1))) (h : ¬ Bad v) :
    ∃ w e, w.Perm (List.range' 1 n) ∧ ¬ Bad w ∧ legal w e = true ∧
      inverse v = some (w,e) ∧ forward w e = some v ∧
      ∀ w' e', accepts w' e' v = true → (w',e') = (w,e) :=
  direct_parent p h

example : inverse [] = none ∧ keys [] = [.E] ∧ forward [] .E = some [1] := empty_cases

example (n : Nat) (w : List Nat) (p : List.Perm w (List.range' 1 n)) (a : ¬ Bad w) :
    ((keys w).map (forward w)).Nodup ∧
    (∀ i, 1 ≤ i → i ≤ k w → ((children w).map k).count i = i) ∧
    ((children w).map k).count (k w + 1) = 1 := by
  obtain ⟨_,_,x,_,_,y,z,_⟩ := forward_distribution p a
  exact ⟨x,y,z⟩
end P32

namespace P32
open Word Bijection Result Forest Tree
example (n : Nat) (w : List Nat) (e : Word.Key) (p : w.Perm (List.range' 1 n))
    (a : ¬ Bad w) (h : legal w e = true) :
    ∃ f v, Original (n+1) w (node 1 (relabel Nat.succ f)) ∧
      Original (n+2) v (node 1 (relabel Nat.succ (growOne (Result.key e) f))) ∧
      forward w e = some v ∧ inverse v = some (w,e) := by
  obtain ⟨f,pf,_,_⟩ := standard_forward p a
  obtain ⟨v,_,_,hv,hi,ho,_⟩ := direct_growth p a h
  exact ⟨f,v,psi_iff_original.mp pf.1,psi_iff_original.mp (ho f pf).1,hv,hi⟩
end P32

namespace P32
open Tree Forest Correction Word
-- Four nonroot labels. Keep the same numerical ranks on both sides.
example :
    let f := [node 1 [node 2 [], node 3 [node 4 []]]]
    let g := transport [1,2,3,4] [1,2,3,4] f
    leafRank [1,2,3,4] f = 2 ∧ invCase 1 [2,3,4] f = .second ∧
    g = [node 1 [node 2 [node 3 []], node 4 []]] ∧ leafRank [1,2,3,4] g = 3 :=
  by
    dsimp only
    have he : encode [1,2,3,4] [node 1 [node 2 [], node 3 [node 4 []]]] =
        [.block 0 1 0, .leaf, .block 0 0 0, .leaf] := by
      simp [encode,recover,cut,contents,left,atLabel,roots,Forest.Key.ofSlot,tag]
      <;> rfl
    unfold transport
    rw [he]
    refine ⟨?_,?_,rfl,?_⟩ <;> simp [invCase,leafRank,leaves,contents,left,atLabel,cut,roots,decode,correct,push,grow,key] <;> rfl

example : checkRow [1,2,3]
    [[1,2,3,4], [1,4,2,3], [1,3,2,4], [2,1,3,4], [1,3,4,2], [2,4,1,3], [2,3,4,1]] = true ∧
    checkRow [2,1,3] [[3,1,2,4], [3,1,4,2], [3,2,1,4], [3,2,4,1]] = true := by
  decide +kernel
end P32
