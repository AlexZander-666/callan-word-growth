import Records

/-!
Word-side tests from the word-rule paper. Indices in this file are zero-based. Arithmetic on
letters and indices is natural. Contributions and the differences compared
across the two words are integers. A missing minimum or predecessor propagates
as none, never as a new letter of the alphabet.
-/

namespace P32.Word

def tails : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (x :: xs) :: tails xs

theorem mem_tails {w s : List Nat} :
    s ∈ tails w ↔ ∃ l : List Nat, w = l ++ s := by
  induction w with
  | nil => simp [tails]
  | cons a w ih =>
    rw [tails, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact ⟨[], rfl⟩
      · exact ⟨a :: l, rfl⟩
    · rintro ⟨_ | ⟨b, l⟩, he⟩
      · exact .inl he.symm
      · exact .inr ⟨l, (List.cons.inj he).2⟩

def firstRise : List Nat → Option Nat
  | x :: y :: _ => if x < y then some y else none
  | _ => none

/-- Ascent tops in occurrence order. Only their values are compared. -/
def tops (w : List Nat) : List Nat := (tails w).filterMap firstRise

theorem mem_tops (w : List Nat) (y : Nat) : y ∈ tops w ↔ Top w y := by
  rw [tops, List.mem_filterMap]
  constructor
  · rintro ⟨_ | ⟨x, _ | ⟨a, r⟩⟩, hs, he⟩
    · contradiction
    · contradiction
    · obtain ⟨l, rfl⟩ := mem_tails.mp hs
      by_cases hx : x < a
      · simp [firstRise, hx] at he
        subst a
        exact ⟨l, r, x, by simp, hx⟩
      · simp [firstRise, hx] at he
  · rintro ⟨l, r, x, rfl, hx⟩
    exact ⟨x :: y :: r, mem_tails.mpr ⟨l, by simp⟩, by simp [firstRise, hx]⟩

def lastPair (x y : Nat) : List Nat → Bool
  | [] => false
  | z :: r => decide (z < x) && r.any (fun t ↦ decide (y < t))

def startsBad : List Nat → Bool
  | x :: y :: r => decide (x < y) && (tails r).any (lastPair x y)
  | _ => false

/-- Direct test for the forbidden adjacent pair and its two later letters. -/
def bad (w : List Nat) : Bool := (tails w).any startsBad

theorem bad_iff (w : List Nat) : bad w = true ↔ Bad w := by
  rw [bad, List.any_eq_true]
  constructor
  · rintro ⟨_ | ⟨x, _ | ⟨y, r⟩⟩, hs, he⟩
    · contradiction
    · contradiction
    · obtain ⟨l, rfl⟩ := mem_tails.mp hs
      simp only [startsBad, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at he
      obtain ⟨hxy, _ | ⟨z, q⟩, hz, hh⟩ := he
      · contradiction
      obtain ⟨b, rfl⟩ := mem_tails.mp hz
      simp only [lastPair, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hh
      obtain ⟨hzx, t, ht, hyt⟩ := hh
      obtain ⟨c, r', rfl⟩ := List.append_of_mem ht
      exact ⟨l, b, c, r', x, y, z, t, by simp, hzx, hxy, hyt⟩
  · rintro ⟨l, b, c, r, x, y, z, t, rfl, hzx, hxy, hyt⟩
    refine ⟨x :: y :: (b ++ z :: (c ++ t :: r)), mem_tails.mpr ⟨l, by simp⟩, ?_⟩
    simp only [startsBad, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    exact ⟨hxy, z :: (c ++ t :: r), mem_tails.mpr ⟨b, rfl⟩, by simp [lastPair, hzx, hyt]⟩

/-- A position is the second letter of a descent. -/
def descents (w : List Nat) : List Nat :=
  (List.range' 1 (w.length - 1)).filter fun i ↦ decide (w.getD i 0 < w.getD (i-1) 0)

def leftBlock (w : List Nat) (i : Nat) : List Nat :=
  (((w.take i).reverse).takeWhile fun x ↦ decide (w.getD i 0 < x)).reverse

def width (w : List Nat) (i : Nat) : Nat := k (leftBlock w i)

def rightBlock (w : List Nat) (p : Nat) : List Nat :=
  (w.drop (p+1)).takeWhile fun x ↦ decide (w.getD p 0 ≤ x)

/-- Strict records when scanning to the left from i, stopping below the bound. -/
def leftRecords (w : List Nat) (i bound : Nat) : List Nat :=
  ((List.range i).reverse.filter fun p ↦
    ((w.drop (p+1)).take (i-p)).all fun x ↦ decide (w.getD p 0 < x)).takeWhile
      fun p ↦ decide (bound ≤ w.getD p 0)

def rewriteMark (w : List Nat) (b p : Nat) : Option Nat :=
  if w.getD (p+1) 0 < b then some b else
    let r := rightBlock w p
    let a := tops r
    (r.filter fun c ↦ decide (c < b) && !(a.contains c)).max?

/-- b_i(bound), evaluated only for descents in the matching rule. -/
def mark (w : List Nat) (i : Nat) (bound : Nat := 0) : Option Nat := do
  let b ← (leftBlock w i).min?
  (leftRecords w i bound).foldlM (rewriteMark w) b

/-- c_ih with the strict cutoff on the left and inclusive cutoff on the right. -/
def contribution (w : List Nat) (i h : Nat) : Option Int := do
  let z ← ((w.drop i).take (h+1-i)).min?
  let x := w.getD h 0
  if z = x then return 0
  let t ← mark w i (z+1)
  if w.getD (h-1) 0 < x then return if t < x then 1 else 0
  let b ← mark w h z
  return if t < b then 1 - (width w h : Int) else 0

/-- Sum of contributions strictly to the right of i. -/
def extra (w : List Nat) (i : Nat) : Option Int :=
  (List.range' (i+1) (w.length - (i+1))).foldlM
    (fun s h ↦ do return s + (← contribution w i h)) 0

def sameDescent (w v : List Nat) (i r : Nat) : Bool :=
  match mark w i, mark v r with
  | some b, some c =>
    b+1 == c && width w i == width v r &&
      match extra v r, extra w i with
      | some f, some g => f - g == 0
      | _, _ => false
  | _, _ => false

/-- M(w,v) compares each old descent with a descent in the candidate word. -/
def consistent (w v : List Nat) : Bool :=
  (descents w).all fun i ↦ (descents v).any fun r ↦ sameDescent w v i r

inductive Key where
  | E
  | segment (a j : Nat)
  deriving Repr, DecidableEq, BEq

def legal (w : List Nat) : Key → Bool
  | .E => true
  | .segment a j => decide (1 ≤ j ∧ j ≤ k w ∧ 1 ≤ a ∧ a + j ≤ k w + 1)

def segmentData (v : List Nat) : Option (Nat × Nat) := do
  guard (2 ≤ v.length)
  match (descents v).filter (fun i ↦ mark v i == some 2) with
  | [s] =>
    let l ← extra v s
    guard (0 ≤ l)
    return (1 + l.toNat, width v s)
  | _ => none

def readKey (v : List Nat) : Option Key :=
  if v = [1] ∨ (tops v).contains 2 then some .E
  else (segmentData v).map fun (a,j) ↦ .segment a j

theorem readKey_E_iff (v : List Nat) : readKey v = some .E ↔ v = [1] ∨ Top v 2 := by
  unfold readKey
  split
  · next h => exact iff_of_true rfl (by simpa [mem_tops] using h)
  · next h =>
    have hn : ¬(v = [1] ∨ Top v 2) := by simpa [mem_tops] using h
    cases segmentData v <;> simp [hn]

def admissible (w : List Nat) : Bool := w.isPerm (List.range' 1 w.length) && !bad w

theorem admissible_iff (w : List Nat) :
    admissible w = true ↔ w.Perm (List.range' 1 w.length) ∧ ¬ Bad w := by
  simp [admissible, List.isPerm_iff, ← bad_iff]

/-- A single executable relation for forward and inverse selection. -/
def accepts (w : List Nat) (key : Key) (v : List Nat) : Bool :=
  admissible w && admissible v && legal w key && decide (readKey v = some key) &&
    match key with
    | .E => insertE w == v && deleteE v == w
    | .segment _ j =>
      v.isPerm (1 :: w.map Nat.succ) && (tops v).isPerm ((tops w).map Nat.succ) &&
      k v + j == k w + 1 && consistent w v

/-- Search by extending the reversed prefix one unused letter at a time.
Fuel is the remaining length. No list of completed words is built. -/
def pick (test : List Nat → Bool) : Nat → List Nat → List Nat → Option (List Nat)
  | 0, rev, _ => if test rev.reverse then some rev.reverse else none
  | n+1, rev, rest =>
    rest.findSome? fun a ↦ pick test n (a :: rev) (rest.erase a)

theorem pick_sound (test : List Nat → Bool) (n : Nat) (rev rest v : List Nat)
    (hlen : rest.length = n) (hp : pick test n rev rest = some v) :
    test v = true ∧ ∃ p, v = rev.reverse ++ p ∧ p.Perm rest := by
  induction n generalizing rev rest with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hlen
    rw [pick] at hp
    split at hp
    · next ht =>
      obtain rfl := Option.some.inj hp
      exact ⟨ht, [], by simp, .refl _⟩
    · contradiction
  | succ n ih =>
    rw [pick, List.findSome?_eq_some_iff] at hp
    obtain ⟨l, a, r, he, hq, _⟩ := hp
    have ha : a ∈ rest := by simp [he]
    have hh : (rest.erase a).length = n := by rw [List.length_erase_of_mem ha, hlen]; rfl
    obtain ⟨ht, p, hv, hperm⟩ := ih (a :: rev) _ hh hq
    exact ⟨ht, a :: p, by simpa using hv, (hperm.cons a).trans (List.perm_cons_erase ha).symm⟩

theorem pick_complete (test : List Nat → Bool) (n : Nat) (rev rest p : List Nat)
    (hlen : rest.length = n) (hp : p.Perm rest) (ht : test (rev.reverse ++ p) = true) :
    (pick test n rev rest).isSome = true := by
  induction n generalizing rev rest p with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hlen
    obtain rfl := hp.eq_nil
    simp at ht
    simp [pick, ht]
  | succ n ih =>
    cases p with
    | nil => simp [← hp.nil_eq] at hlen
    | cons a p =>
      have ha : a ∈ rest := hp.mem_iff.mp (.head _)
      have hh : (rest.erase a).length = n := by rw [List.length_erase_of_mem ha, hlen]; rfl
      rw [pick, List.findSome?_isSome_iff]
      refine ⟨a, ha, ih _ _ p hh (hp.trans (List.perm_cons_erase ha)).cons_inv ?_⟩
      simpa using ht

def selectWord (xs : List Nat) (test : List Nat → Bool) : Option (List Nat) :=
  pick test xs.length [] xs

theorem selectWord_sound {xs v : List Nat} {test : List Nat → Bool}
    (hp : selectWord xs test = some v) : v.Perm xs ∧ test v = true := by
  obtain ⟨ht, p, rfl, hperm⟩ := pick_sound test _ [] xs v rfl hp
  exact ⟨hperm, ht⟩

theorem selectWord_iff (xs : List Nat) (test : List Nat → Bool) :
    (selectWord xs test).isSome = true ↔ ∃ p, p.Perm xs ∧ test p = true := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    exact ⟨p, selectWord_sound hp⟩
  · rintro ⟨p, hp, ht⟩
    exact pick_complete test _ [] xs p rfl hp ht

def forward (w : List Nat) (key : Key) : Option (List Nat) :=
  match key with
  | .E => if admissible w then some (insertE w) else none
  | .segment _ _ =>
    if legal w key then selectWord (1 :: w.map Nat.succ) (accepts w key) else none

def inverse (v : List Nat) : Option (List Nat × Key) := do
  if !admissible v then return ← none
  let key ← readKey v
  match key with
  | .E => return (deleteE v, .E)
  | .segment _ _ =>
    let w ← selectWord (deleteE v) (fun w ↦ accepts w key v)
    return (w, key)

/-- Enumerate all keys in increasing j and then increasing a. -/
def keys (w : List Nat) : List Key :=
  .E :: (List.range' 1 (k w)).flatMap fun j ↦
    (List.range' 1 (k w - j + 1)).map fun a ↦ .segment a j

theorem mem_keys (w : List Nat) (key : Key) : key ∈ keys w ↔ legal w key = true := by
  cases key with
  | E => simp [keys, legal]
  | segment a j =>
    simp [keys, legal, List.mem_range']
    constructor
    · rintro ⟨p, ⟨i, hi, hpi⟩, q, ⟨t, ht, hqt⟩, rfl, rfl⟩
      omega
    · rintro ⟨hj, hjk, ha, haj⟩
      exact ⟨j, ⟨j-1, by omega, by omega⟩, a, ⟨a-1, by omega, by omega⟩, rfl, rfl⟩

theorem accepts_insertE (w : List Nat) (hw : admissible w = true) :
    accepts w .E (insertE w) = true := by
  obtain ⟨hp, hb⟩ := (admissible_iff w).mp hw
  obtain ⟨hv, he, _, ht, hd⟩ := insertE_spec _ _ hp
  have hl := hv.length_eq
  simp only [List.length_range'] at hl
  have ha : admissible (insertE w) = true :=
    (admissible_iff _).mpr ⟨by rw [hl]; exact hv, he.mpr hb⟩
  simp [accepts, hw, ha, legal, (readKey_E_iff _).mpr ht, hd]

theorem accepts_deleteE (v : List Nat) (hv : admissible v = true) (ht : readKey v = some .E) :
    accepts (deleteE v) .E v = true := by
  obtain ⟨hp, hb⟩ := (admissible_iff v).mp hv
  have hc := (readKey_E_iff _).mp ht
  cases hl : v.length with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    rcases hc with h | h
    · contradiction
    · exact False.elim (List.not_mem_nil h.mem)
  | succ n =>
    rw [hl] at hp
    obtain ⟨hw, he, _, hr⟩ := deleteE_spec v n hp hc
    have hh := hw.length_eq
    simp only [List.length_range'] at hh
    have ha : admissible (deleteE v) = true :=
      (admissible_iff _).mpr ⟨by rw [hh]; exact hw, he.mpr hb⟩
    have hr' := accepts_insertE _ ha
    rw [hr] at hr'
    exact hr'

theorem forward_sound {w v : List Nat} {key : Key}
    (hf : forward w key = some v) : accepts w key v = true := by
  cases key with
  | E =>
    simp only [forward] at hf
    split at hf
    · next hw => obtain rfl := Option.some.inj hf; exact accepts_insertE _ hw
    · contradiction
  | segment a j =>
    simp only [forward] at hf
    split at hf
    · exact (selectWord_sound hf).2
    · contradiction

theorem inverse_sound {w v : List Nat} {key : Key}
    (hi : inverse v = some (w,key)) : accepts w key v = true := by
  cases hv : admissible v with
  | false => simp [inverse, hv] at hi
  | true =>
    cases ht : readKey v with
    | none => simp [inverse, hv, ht] at hi
    | some g =>
      cases g with
      | E =>
        simp [inverse, hv, ht] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact accepts_deleteE _ hv ht
      | segment a j =>
        cases hp : selectWord (deleteE v) (fun w ↦ accepts w (.segment a j) v) with
        | none => simp [inverse, hv, ht, hp] at hi
        | some p =>
          simp [inverse, hv, ht, hp] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact (selectWord_sound hp).2

/-- A result is returned exactly when the executable relation has a witness.
This statement does not assume or assert that the witness is unique. -/
theorem forward_iff (w : List Nat) (key : Key) :
    (forward w key).isSome = true ↔ ∃ v, accepts w key v = true := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v, forward_sound hv⟩
  · rintro ⟨v, hv⟩
    have hh := hv
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨⟨⟨hw, _⟩, hl⟩, _⟩, hs⟩ := hh
    cases key with
    | E => simp [forward, hw]
    | segment a j =>
      simp only [forward, if_pos hl, selectWord_iff]
      simp only [Bool.and_eq_true, List.isPerm_iff] at hs
      exact ⟨v, hs.1.1.1, hv⟩

theorem inverse_iff (v : List Nat) :
    (inverse v).isSome = true ↔ ∃ w key, accepts w key v = true := by
  constructor
  · intro h
    obtain ⟨⟨w,key⟩, hp⟩ := Option.isSome_iff_exists.mp h
    exact ⟨w, key, inverse_sound hp⟩
  · rintro ⟨w, key, hw⟩
    have hh := hw
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hh
    obtain ⟨⟨⟨⟨_, hv⟩, _⟩, ht⟩, hs⟩ := hh
    cases key with
    | E => simp [inverse, hv, ht]
    | segment a j =>
      simp only [Bool.and_eq_true, List.isPerm_iff] at hs
      have hp : w.Perm (deleteE v) := by
        have hm := (hs.1.1.1.erase 1).map Nat.pred
        simpa [deleteE, Function.comp_def] using hm.symm
      have hi := (selectWord_iff (deleteE v) (fun p ↦ accepts p (.segment a j) v)).mpr
        ⟨w, hp, hw⟩
      obtain ⟨p, he⟩ := Option.isSome_iff_exists.mp hi
      simp [inverse, hv, ht, he]

theorem accepted_valid {w v : List Nat} {key : Key} (h : accepts w key v = true) :
    (w.Perm (List.range' 1 w.length) ∧ ¬ Bad w) ∧
    (v.Perm (List.range' 1 v.length) ∧ ¬ Bad v) ∧
    key ∈ keys w ∧ readKey v = some key := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hw, hv⟩, hl⟩, ht⟩, _⟩ := h
  exact ⟨(admissible_iff _).mp hw, (admissible_iff _).mp hv, (mem_keys _ _).mpr hl, ht⟩

/-- Uniqueness of the key given a child. Parent uniqueness for segments is
a different assertion and is not used here. -/
theorem accepted_key_unique {w u v : List Nat} {key key' : Key}
    (hw : accepts w key v = true) (hu : accepts u key' v = true) : key = key' :=
  Option.some.inj ((accepted_valid hw).2.2.2.symm.trans (accepted_valid hu).2.2.2)

def checkPair (w : List Nat) (key : Key) (v : List Nat) : Bool :=
  accepts w key v && forward w key == some v && inverse v == some (w, key)

def checkRow (w : List Nat) (vs : List (List Nat)) : Bool :=
  (keys w).length == vs.length && ((keys w).zip vs).all (fun (key,v) ↦ checkPair w key v)

#guard checkRow [] [[1]]
#guard checkRow [1,2,3]
  [[1,2,3,4], [1,4,2,3], [1,3,2,4], [2,1,3,4], [1,3,4,2], [2,4,1,3], [2,3,4,1]]
#guard checkRow [2,1,3] [[3,1,2,4], [3,1,4,2], [3,2,1,4], [3,2,4,1]]
#guard checkPair [1,3,2] .E [1,2,4,3]
#guard checkPair [1,4,2,3,5] (.segment 2 3) [2,6,3,5,1,4]
#guard inverse [] == none
#guard keys [] == [.E]
#guard !(legal [2,1,3] (.segment 3 1)) && !(legal [2,1,3] (.segment 2 2))
#guard mark [1,4,2,3] 2 == some 2 && mark [1,4,2,3] 2 3 == some 4 &&
  extra [1,4,2,3] 2 == some 0
#guard tops [2,6,3,5,1,4] == [6,5,4] && k [2,6,3,5,1,4] == 2 &&
  descents [2,6,3,5,1,4] == [2,4] && leftBlock [2,6,3,5,1,4] 4 == [2,6,3,5] &&
  [3,4,5].map (contribution [2,6,3,5,1,4] 2) == [some 0, some 0, some 1]
#guard [2,4].map (fun i ↦ (mark [2,6,3,5,1,4] i,
  width [2,6,3,5,1,4] i, extra [2,6,3,5,1,4] i)) == [(some 3,1,some 1),(some 2,3,some 1)]

-- Substitution of the four terminal extensions fails the complete row check.
#guard !(checkRow [1,2,3] [[2,3,4,1], [1,3,4,2], [1,2,4,3], [1,2,3,4]])
-- Interchanging 1423 and 1243 violates the respective operation tests.
#guard !(accepts [1,2,3] (.segment 1 1) [1,2,4,3]) &&
       !(accepts [1,3,2] .E [1,4,2,3])

-- The deliberately wrong pair of maps is a two-sided inverse on these two
-- keys, but each entry separately fails the specified word relation.
def switched : Key → Option (List Nat)
  | .segment 1 1 => some [1,3,2,4]
  | .segment 2 1 => some [1,4,2,3]
  | _ => none

def switchedBack : List Nat → Option Key
  | [1,3,2,4] => some (.segment 1 1)
  | [1,4,2,3] => some (.segment 2 1)
  | _ => none

#guard [Key.segment 1 1, .segment 2 1].all fun key ↦
  match switched key with
  | some v =>
    switchedBack v == some key && (switchedBack v).bind switched == some v &&
    !(accepts [1,2,3] key v) && inverse v != some ([1,2,3], key)
  | none => false

-- A negative contribution cannot be represented by natural subtraction.
#guard admissible [1,3,2,5,6,4] && contribution [1,3,2,5,6,4] 2 5 == some (-1)

-- Exhaustive executable checks in these finite ranges only.
#guard (List.range 5).all fun n ↦
  (selectWord (List.range' 1 n) (fun w ↦ admissible w && (keys w).any fun key ↦
    match forward w key with
    | none => true
    | some v => inverse v != some (w,key))).isNone

#guard (List.range' 1 5).all fun n ↦
  (selectWord (List.range' 1 n) (fun v ↦ admissible v &&
    match inverse v with
    | none => true
    | some (w,key) => forward w key != some v)).isNone


end P32.Word
