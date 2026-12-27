import Marks
import Word

/-!
Minimum-cut recurrences for the width and the left-record mark in the word-rule paper.
For markAt, left is nearest first, and excludes the descent pair y,a.
For width the position is the zero-based index of a. The two descriptions
share a concrete decomposition of the input word, without using a tree.
-/

namespace P32.MinCut

open Marks

/-- A new small letter at the end closes every earlier scan block. -/
theorem stop_after (lo prev m : Nat) (r v : List Nat) (hm : m < lo) :
    nonTopsAfter lo prev (r ++ m :: v) = nonTopsAfter lo prev r := by
  induction r generalizing prev with
  | nil => simp [nonTopsAfter, Nat.not_lt_of_ge (Nat.le_of_lt hm)]
  | cons x r ih =>
    rw [List.cons_append, nonTopsAfter, nonTopsAfter]
    simp only [ih x]

theorem records_left (lower lo cur m : Nat) (left r v : List Nat)
    (h : ∀ x ∈ left, m < x) :
    recordsFrom lower left lo cur (r ++ m :: v) = recordsFrom lower left lo cur r := by
  induction left generalizing lo cur r with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (.head _)
    have hxs : ∀ z ∈ xs, m < z := fun z hz ↦ h z (.tail _ hz)
    rw [recordsFrom, recordsFrom, stop_after x cur m r v hx]
    change (if x < lo then
      if x < lower then [] else (cur,cur :: nonTopsAfter x cur r) ::
        recordsFrom lower xs x x ((cur :: r) ++ m :: v)
      else recordsFrom lower xs lo x ((cur :: r) ++ m :: v)) = _
    rw [ih x x _ hxs, ih lo x _ hxs]

/-- All cutoffs give exactly the old left mark. -/
theorem markAt_left (lower y a m : Nat) (left r v : List Nat)
    (h : ∀ x ∈ y :: left, m < x) :
    markAt lower y a left (r ++ m :: v) = markAt lower y a left r := by
  unfold markAt
  rw [records_left _ _ _ _ _ _ _ h]

theorem records_min (lower m cur : Nat) (left r : List Nat)
    (h : ∀ x ∈ left, m < x) : recordsFrom lower left m cur r = [] := by
  induction left generalizing cur r with
  | nil => rfl
  | cons x xs ih =>
    rw [recordsFrom, if_neg (Nat.not_lt_of_ge (Nat.le_of_lt (h x (.head _))))]
    exact ih _ _ fun z hz ↦ h z (.tail _ hz)

theorem minimum_eq (m y : Nat) (left : List Nat) (h : ∀ x ∈ left, m < x) :
    (y :: left).min? = some (leftMinimum m y left) := by
  induction left generalizing y with
  | nil => rfl
  | cons x xs ih =>
    rw [List.min?_cons, ih x (fun z hz ↦ h z (.tail _ hz)), leftMinimum,
      if_pos (h x (.head _))]
    rfl

/-- At the cut U = reverse(left) ++ [y], the mark is the minimum of U. -/
theorem markAt_cut (lower y m : Nat) (left v : List Nat)
    (h : ∀ x ∈ y :: left, m < x) :
    (left.reverse ++ [y]).min? = some (markAt lower y m left v) := by
  rw [markAt, records_min lower m m _ _ h]
  change (left.reverse ++ [y]).min? = some (leftMinimum m y left)
  have hm := minimum_eq m y left (fun z hz ↦ h z (.tail _ hz))
  rw [List.min?_eq_some_iff] at hm ⊢
  have eq : ∀ z, z ∈ left.reverse ++ [y] ↔ z ∈ y :: left := by
    intro z
    simp [or_comm]
  exact ⟨(eq _).mpr hm.1, fun z hz ↦ hm.2 z ((eq _).mp hz)⟩

/-- The step at m reads the whole of V when every letter of V exceeds m. -/
def wholeStep (m : Nat) : List Nat → Step
  | [] => (0, [])
  | p :: r => (p, p :: nonTopsAfter m p r)

theorem records_right (lower lo cur m : Nat) (left r u : List Nat)
    (hu : ∀ x ∈ u, m < x) (hl : ∀ x ∈ left, m < x) (hm : m < lo) :
    recordsFrom lower (left ++ m :: u.reverse) lo cur r =
      recordsFrom lower left lo cur r ++
        (if m < lower then [] else [wholeStep m (left.reverse ++ cur :: r)]) := by
  induction left generalizing lo cur r with
  | nil =>
    simp only [List.nil_append, List.reverse_nil, recordsFrom, if_pos hm]
    rw [records_min lower m m _ _ (by simpa using hu)]
    rfl
  | cons x xs ih =>
    have hx := hl x (.head _)
    have hxs : ∀ z ∈ xs, m < z := fun z hz ↦ hl z (.tail _ hz)
    rw [List.cons_append, recordsFrom, recordsFrom]
    by_cases hxl : x < lo
    · rw [if_pos hxl, if_pos hxl]
      by_cases hcut : x < lower
      · simp [hcut, Nat.lt_trans hx hcut]
      · rw [if_neg hcut, if_neg hcut, ih x x _ hxs hx]
        simp
    · rw [if_neg hxl, if_neg hxl, ih lo x _ hxs hm]
      simp

theorem minimum_right (a y m : Nat) (left u : List Nat) (h : m < a) :
    leftMinimum a y (left ++ m :: u.reverse) = leftMinimum a y left := by
  induction left generalizing y with
  | nil => simp [leftMinimum, Nat.not_lt_of_ge (Nat.le_of_lt h)]
  | cons x xs ih => simp [leftMinimum, ih]

/-- The right side is processed first in isolation. When m is retained, exactly
one update is applied after that scan, on the whole right word V. -/
theorem markAt_right (lower y a m : Nat) (left r u : List Nat)
    (hu : ∀ x ∈ u, m < x) (hl : ∀ x ∈ y :: left, m < x) (ha : m < a) :
    markAt lower y a (left ++ m :: u.reverse) r =
      let s := wholeStep m (left.reverse ++ y :: a :: r)
      let b := markAt lower y a left r
      if m < lower then b else update s.2 s.1 b := by
  unfold markAt
  rw [minimum_right _ _ _ _ _ ha]
  have he := records_right lower a a m (y :: left) r u hu hl ha
  simp only [List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append] at he
  rw [he]
  by_cases h : m < lower <;> simp [h, scan, List.foldl_append]

/-- The left block at position length l is read by reversing l, taking a run
above a, and restoring the order. -/
theorem block_eq (l r : List Nat) (a : Nat) :
    Word.leftBlock (l ++ a :: r) l.length =
      (l.reverse.takeWhile (fun x ↦ decide (a < x))).reverse := by
  simp [Word.leftBlock, List.getD_eq_getElem?_getD]

theorem width_left (l r v : List Nat) (a m : Nat) :
    Word.width (l ++ a :: (r ++ m :: v)) l.length =
      Word.width (l ++ a :: r) l.length := by
  rw [Word.width, Word.width, block_eq, block_eq]

theorem block_cut (u v : List Nat) (m : Nat) (hu : ∀ x ∈ u, m < x) :
    Word.leftBlock (u ++ m :: v) u.length = u := by
  rw [block_eq]
  have h : ∀ x ∈ u.reverse, m < x := by simpa using hu
  have he : ∀ t : List Nat, (∀ x ∈ t, m < x) →
      t.takeWhile (fun x ↦ decide (m < x)) = t := by
    intro t ht
    induction t with
    | nil => rfl
    | cons x xs ih =>
      have hx := ht x (.head _)
      simp [List.takeWhile, hx, ih (fun z hz ↦ ht z (.tail _ hz))]
  rw [he _ h, List.reverse_reverse]

theorem width_cut (u v : List Nat) (m : Nat) (hu : ∀ x ∈ u, m < x) :
    Word.width (u ++ m :: v) u.length = k u := by
  rw [Word.width, block_cut u v m hu]

theorem run_stop (a m : Nat) (l r : List Nat) (ha : m < a) :
    (l ++ m :: r).takeWhile (fun x ↦ decide (a < x)) =
      l.takeWhile (fun x ↦ decide (a < x)) := by
  induction l with
  | nil => simp [List.takeWhile, Nat.not_lt_of_ge (Nat.le_of_lt ha)]
  | cons x xs ih => simp [List.takeWhile, ih]

theorem block_right (u l r : List Nat) (a m : Nat) (ha : m < a) :
    Word.leftBlock ((u ++ [m] ++ l) ++ a :: r) (u ++ [m] ++ l).length =
      Word.leftBlock (l ++ a :: r) l.length := by
  rw [block_eq, block_eq, List.reverse_append, List.reverse_append]
  change ((l.reverse ++ m :: u.reverse).takeWhile (fun x ↦ decide (a < x))).reverse = _
  rw [run_stop _ _ _ _ ha]

theorem width_right (u l r : List Nat) (a m : Nat) (ha : m < a) :
    Word.width ((u ++ [m] ++ l) ++ a :: r) (u ++ [m] ++ l).length =
      Word.width (l ++ a :: r) l.length := by
  rw [Word.width, Word.width, block_right _ _ _ _ _ ha]

theorem tail_mem {p b : Nat} {r : List Nat} (ht : Top (p :: r) b) :
    b ∈ r := by
  obtain ⟨_ | ⟨x, l⟩, t, a, he, _⟩ := ht
  · simp only [List.nil_append, List.cons_append, List.nil_append, List.cons.injEq] at he
    simp [he.2]
  · rw [(List.cons.inj he).2]
    simp

theorem top_cons (p x b : Nat) (r : List Nat) :
    Top (p :: x :: r) b ↔ (p < x ∧ b = x) ∨ Top (x :: r) b := by
  constructor
  · rintro ⟨_ | ⟨q, l⟩, t, a, he, ha⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
      exact .inl ⟨by rw [he.1, he.2.1]; exact ha, he.2.1.symm⟩
    · exact .inr ⟨l, t, a, (List.cons.inj he).2, ha⟩
  · rintro (⟨hx, rfl⟩ | ⟨l, t, a, he, ha⟩)
    · exact ⟨[], r, p, rfl, hx⟩
    · exact ⟨p :: l, t, a, congrArg (List.cons p) he, ha⟩

theorem after_sub (m p : Nat) (r : List Nat) :
    ∀ b ∈ nonTopsAfter m p r, b ∈ r := by
  induction r generalizing p with
  | nil => simp [nonTopsAfter]
  | cons x xs ih =>
    intro b hb
    rw [nonTopsAfter] at hb
    split at hb
    · split at hb
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact .head _
        · exact .tail _ (ih x b hb)
      · exact .tail _ (ih x b hb)
    · contradiction

/-- At a strict minimum the candidates for the single additional update
are precisely the letters of V that are not ascent tops in V itself. -/
theorem wholeStep_candidates (m p b : Nat) (r : List Nat) (nd : (p :: r).Nodup)
    (h : ∀ x ∈ r, m < x) :
    b ∈ (wholeStep m (p :: r)).2 ↔ b ∈ p :: r ∧ ¬ Top (p :: r) b := by
  change b ∈ p :: nonTopsAfter m p r ↔ _
  induction r generalizing p with
  | nil =>
    have ht : ¬ Top [p] b := fun hb ↦ List.not_mem_nil (tail_mem hb)
    simp [nonTopsAfter, ht]
  | cons x xs ih =>
    obtain ⟨hp, ht⟩ := List.nodup_cons.mp nd
    have hx := (List.nodup_cons.mp ht).1
    have hz := h x (.head _)
    have hh := ih x ht (fun z hm ↦ h z (.tail _ hm))
    rw [nonTopsAfter, if_pos hz]
    by_cases he : b = p
    · subst b
      have hn : ¬ Top (p :: x :: xs) p := fun hh ↦ hp (tail_mem hh)
      simp [hn]
    rw [top_cons]
    by_cases hb : b = x
    · subst b
      have hn : ¬ Top (x :: xs) x := fun htop ↦ hx (tail_mem htop)
      have hm : x ∉ nonTopsAfter m x xs := fun hm ↦ hx (after_sub m x xs x hm)
      by_cases hxp : x ≤ p
      · simp [hxp, Nat.not_lt_of_ge hxp, hn]
      · simp [hxp, Nat.lt_of_not_ge hxp, hn, hm, he]
    · simp only [List.mem_cons, hb, false_or] at hh
      split <;> simp [he, hb, hh]

def nonTops (v : List Nat) : List Nat := v.filter fun x ↦ !(Word.tops v).contains x

theorem wholeStep_update (m p b : Nat) (r : List Nat) (nd : (p :: r).Nodup)
    (h : ∀ x ∈ r, m < x) :
    update (wholeStep m (p :: r)).2 (wholeStep m (p :: r)).1 b =
      update (nonTops (p :: r)) p b := by
  apply update_ext
  intro x
  rw [wholeStep_candidates _ _ _ _ nd h]
  simp [nonTops, Word.mem_tops]

theorem above_split {left r v : List Nat} {m p y a : Nat}
    (he : left.reverse ++ y :: a :: r = p :: v) (h : ∀ x ∈ p :: v, m < x) :
    (∀ x ∈ y :: left, m < x) ∧ m < a ∧ ∀ x ∈ v, m < x := by
  refine ⟨?_, h a (by rw [← he]; simp), fun x hx ↦ h x (.tail _ hx)⟩
  intro x hx
  apply h
  rw [← he]
  rcases List.mem_cons.mp hx with rfl | hx
  · simp
  · simp [hx]

/-- The exact recurrence for the mark. Write V both as p :: v and as the pointed word
reverse(left) ++ y :: a :: r. The pivot p is the first letter of V. -/
theorem right_recurrence (lower m p y a : Nat) (left r u v : List Nat)
    (he : left.reverse ++ y :: a :: r = p :: v) (nd : (p :: v).Nodup)
    (hu : ∀ x ∈ u, m < x) (h : ∀ x ∈ p :: v, m < x) :
    markAt lower y a (left ++ m :: u.reverse) r =
      if m < lower then markAt lower y a left r
      else update (nonTops (p :: v)) p (markAt lower y a left r) := by
  obtain ⟨hl, ha, hv⟩ := above_split he h
  rw [markAt_right _ _ _ _ _ _ _ hu hl ha, he]
  dsimp only
  rw [wholeStep_update m p _ v nd hv]

theorem last_defined (s : List Step) (p b : Nat) (n : List Nat)
    (hd : Defined (s ++ [(p,n)]) b) (hb : scan s b ≤ p) :
    ∃ z ∈ n, z < scan s b := by
  induction s generalizing b with
  | nil => exact hd.1 hb
  | cons step s ih =>
    obtain ⟨q,t⟩ := step
    exact ih (update t q b) hd.2 hb

/-- In the branch requiring a predecessor the resulting mark is the greatest
candidate strictly below the old mark. In particular totalization is unused. -/
theorem right_predecessor (lower m p y a : Nat) (left r u v : List Nat)
    (he : left.reverse ++ y :: a :: r = p :: v) (nd : (p :: v).Nodup)
    (hu : ∀ x ∈ u, m < x) (h : ∀ x ∈ p :: v, m < x)
    (hy : a < y) (hc : lower ≤ m) (hb : markAt lower y a left r ≤ p) :
    let b := markAt lower y a left r
    let c := markAt lower y a (left ++ m :: u.reverse) r
    c ∈ nonTops (p :: v) ∧ c < b ∧ ∀ z ∈ nonTops (p :: v), z < b → z ≤ c := by
  obtain ⟨hl, ha, hv⟩ := above_split he h
  have hd := markAt_defined lower hy (left ++ m :: u.reverse) r
  have hs := records_right lower a a m (y :: left) r u hu hl ha
  simp only [List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append,
    if_neg (Nat.not_lt_of_ge hc), he] at hs
  rw [hs, minimum_right _ _ _ _ _ ha] at hd
  have hw := last_defined _ p _ (wholeStep m (p :: v)).2 hd hb
  obtain ⟨z, hz, hzb⟩ := hw
  have hn : z ∈ nonTops (p :: v) := by
    simpa [nonTops, Word.mem_tops] using (wholeStep_candidates m p z v nd hv).mp hz
  dsimp only
  rw [right_recurrence _ _ _ _ _ _ _ _ _ he nd hu h, if_neg (Nat.not_lt_of_ge hc),
    update, if_pos hb]
  exact predBelow_spec ⟨z, hn, hzb⟩

-- Left, cut, and right examples. The lower bound equal to the minimum
-- retains its update, and the next larger bound drops just that update.
example : markAt 0 6 3 [2] [5,1,4] = markAt 0 6 3 [2] [5] := by decide
example : markAt 4 6 3 [2] [5,1,4] = 6 := by decide
example : markAt 0 5 1 [3,6,2] [4] = 2 ∧ Word.width [2,6,3,5,1,4] 4 = 3 := by decide
example : markAt 1 4 2 [1] [3] = 2 ∧ markAt 2 4 2 [1] [3] = 4 := by decide
example : markAt 2 6 3 [2,8,7] [5,4] = 4 ∧ markAt 3 6 3 [2,8,7] [5,4] = 6 := by decide
example : Word.width [7,8,2,6,3,5,4] 4 = Word.width [6,3,5,4] 1 := by decide


end P32.MinCut
