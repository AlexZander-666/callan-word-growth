import Std
/- Proof-only section coordinates in increasing label order.
A block has a roots before it, d+1 children and r roots after it. -/
namespace P32.Correction
inductive Entry where
  | leaf
  | block (a d r : Nat)
  deriving Repr, DecidableEq
open Entry
abbrev Code := List Entry

def fits : Code → Nat → Prop
  | [], n => n = 0
  | leaf :: t, n => ∃ k, n = k+1 ∧ fits t k
  | block a d r :: t, n => n = a+1+r ∧ fits t (a+(d+1)+r)

def push : Entry → Code → Code
  | leaf, block a d r :: t => block a d (r+1) :: leaf :: t
  | block a d (r+1), leaf :: t => leaf :: block a d r :: t
  | e, t => e :: t

def pop : Entry → Code → Entry × Code
  | leaf, block a d r :: t => (block a d (r+1),leaf :: t)
  | block a d (r+1), leaf :: t => (leaf,block a d r :: t)
  | e, t => (e,t)

def correct : Code → Code
  | [] => []
  | e :: t => push e (correct t)

theorem push_pop (e : Entry) (t : Code) :
    push (pop e t).1 (pop e t).2 = e :: t := by
  unfold pop
  split <;> simp [push] <;> grind

theorem pop_len (e : Entry) (t : Code) : (pop e t).2.length = t.length := by
  unfold pop
  split <;> rfl

def undo : Code → Code
  | [] => []
  | e :: t => (pop e t).1 :: undo (pop e t).2
termination_by c => c.length
decreasing_by simp [pop_len]

theorem undo_push (e : Entry) (t : Code) : undo (push e t) = e :: undo t := by
  cases e with
  | leaf =>
    cases t with
    | nil => simp [push,undo,pop]
    | cons y t => cases y <;> simp only [push] <;> rw [undo] <;> rfl
  | block a d r =>
    cases r with
    | zero => simp only [push]; rw [undo]; rfl
    | succ r =>
      cases t with
      | nil => simp [push,undo,pop]
      | cons y t => cases y <;> simp only [push] <;> rw [undo] <;> rfl

theorem undo_correct (c : Code) : undo (correct c) = c := by
  induction c with
  | nil => simp [correct, undo]
  | cons e t ih => rw [correct, undo_push, ih]

theorem correct_undo (c : Code) : correct (undo c) = c := by
  induction c using undo.induct with
  | case1 => rw [undo,correct]
  | case2 e t ih => rw [undo,correct,ih,push_pop]

def pairs : Code → List (Nat × Nat)
  | [] => []
  | leaf :: t => pairs t
  | block a d _ :: t => (d+1,a) :: pairs t

theorem push_pairs (e : Entry) (t : Code) : pairs (push e t) = pairs (e::t) := by
  unfold push
  split <;> rfl

theorem correct_pairs (c : Code) : pairs (correct c) = pairs c := by
  induction c with
  | nil => rfl
  | cons e t ih => rw [correct,push_pairs]; cases e <;> simp [pairs,ih]

theorem push_fits (e : Entry) (t : Code) (n : Nat) :
    fits (push e t) n ↔ fits (e::t) n := by
  unfold push
  split
  · simp only [fits, Nat.add_succ]
    constructor
    · rintro ⟨h,k,hk,hr⟩
      have hh := Nat.succ.inj hk
      subst k
      exact ⟨_,h,rfl,hr⟩
    · rintro ⟨k,h,hk,hr⟩
      exact ⟨by omega,_,rfl,hr⟩
  · simp only [fits, Nat.add_succ]
    constructor
    · rintro ⟨k,h,hk,hr⟩
      exact ⟨by omega,_,rfl,hr⟩
    · rintro ⟨h,k,hk,hr⟩
      have hh := Nat.succ.inj hk
      subst k
      exact ⟨_,h,rfl,hr⟩
  · rfl

theorem correct_fits (c : Code) (n : Nat) : fits (correct c) n ↔ fits c n := by
  induction c generalizing n with
  | nil => rfl
  | cons e t ih => rw [correct,push_fits]; cases e <;> simp only [fits,ih]
end P32.Correction

namespace P32.Correction
open Entry

def isLeaf : Entry → Bool
  | leaf => true
  | block .. => false

def touchesLast : Entry → Bool
  | block _ _ 0 => true
  | _ => false

/-- Parent rank of the largest leaf. Rank zero denotes the virtual root.
The tail gives the forest just after promoting the least vertex. -/
def parent : Code → Nat
  | [] => 0
  | _ :: [] => 0
  | e :: h :: t =>
    match parent (h::t) with
    | 0 => if touchesLast e then 1 else 0
    | n+1 => n+2

def bits (c : Code) := c.map isLeaf

theorem length_correct (c : Code) : (correct c).length = c.length := by
  induction c with
  | nil => rfl
  | cons e t ih =>
    rw [correct]
    have h : ∀ (u : Code), (push e u).length = u.length + 1 := by
      intro u
      unfold push
      split <;> rfl
    rw [h,ih]; rfl

theorem bit_push (e h : Entry) (t : Code) :
    bits (push e (h :: t)) =
      (isLeaf h && !touchesLast e) :: (isLeaf e || (isLeaf h && touchesLast e)) :: bits t := by
  cases e with
  | leaf => cases h <;> rfl
  | block a d r => cases r <;> cases h <;> rfl

theorem bits_correct (e : Entry) (t : Code) (n : Nat) (ok : fits (e::t) n) :
    bits (correct (e :: t)) =
      (false :: (bits (e :: t)).dropLast).set (parent (e::t)) true := by
  induction t generalizing e n with
  | nil =>
    cases e with
    | leaf => rfl
    | block a d r => simp only [fits] at ok; omega
  | cons f t ih =>
    obtain ⟨h,u,eq⟩ : ∃ h u, correct (f::t) = h::u := by
      cases hc : correct (f::t) with
      | nil => have z := length_correct (f::t); simp [hc] at z
      | cons h u => exact ⟨h,u,rfl⟩
    obtain ⟨k,hk⟩ : ∃ k, fits (f::t) k := by
      cases e with
      | leaf => obtain ⟨k,_,hh⟩ := ok; exact ⟨k,hh⟩
      | block a d r => exact ⟨_,ok.2⟩
    have hc := ih f k hk
    rw [eq] at hc
    rw [correct,eq,bit_push,parent]
    cases hp : parent (f::t) with
    | zero =>
      simp [bits,hp] at hc
      obtain ⟨he,hu⟩ := hc
      rw [he]
      cases e with
      | leaf => simp [bits,hu,touchesLast,isLeaf]
      | block a d r => cases r <;> simp [bits,hu,touchesLast,isLeaf]
    | succ n =>
      simp [bits,hp] at hc
      obtain ⟨he,hu⟩ := hc
      simp [bits,he,hu]

end P32.Correction
