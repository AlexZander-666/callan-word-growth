import PsiData
import Word
import MinCut
import Pairs

namespace P32.Position
open Forest Word Bijection Correction MinCut

structure Describes (w : List Nat) (f : Forest) : Prop where
  coords : ∀ i ∈ descents w, ∃ x, mark w i = some x ∧ 0 < width w i ∧
    (x,width w i) ∈ contents f ∧ extra w i = some (left x f : Int)
  onto : ∀ x d, (x,d+1) ∈ contents f → ∃ i ∈ descents w, mark w i = some x ∧ width w i = d+1
  inj : ∀ i ∈ descents w, ∀ r ∈ descents w, mark w i = mark w r → i = r

def change (w : List Nat) (x : Nat) := Marks.update (nonTops w) (w.getD 0 0) x

structure Matches (w : List Nat) (f g : Forest) : Prop where
  forward : ∀ x d, (x,d+1) ∈ contents f →
    (change w x,d+1) ∈ contents g ∧ left (change w x) g = left x f
  back : ∀ y d, (y,d+1) ∈ contents g → ∃ x, (x,d+1) ∈ contents f ∧ change w x = y
  inj : ∀ x d y e, (x,d+1) ∈ contents f → (y,e+1) ∈ contents f → change w x = change w y → x=y

end P32.Position
