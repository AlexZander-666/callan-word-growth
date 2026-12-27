import Std

/-!
The auxiliary list N is in strictly increasing order. Its head represents min W;
the pivot p represents the first letter of W. No tree, order standardization or
permutation search is used here. Mark updates also work with unsorted lists.
-/

namespace P32.Marks

/-- Maximum of the entries strictly below b. The default 0 is unused on valid inputs. -/
def predBelow (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x < b then max x (predBelow b xs) else predBelow b xs

/-- One rewrite on the auxiliary list N. -/
def update (N : List Nat) (p b : Nat) : Nat :=
  if b ≤ p then predBelow b N else b

theorem update_of_gt {b p : Nat} (N : List Nat) (h : p < b) : update N p b = b :=
  if_neg (Nat.not_le.mpr h)

theorem predBelow_bound {N : List Nat} {b x : Nat} (hx : x ∈ N) (hxb : x < b) :
    x ≤ predBelow b N := by
  induction N with
  | nil => simp at hx
  | cons y ys ih =>
    rw [predBelow]
    rcases List.mem_cons.mp hx with rfl | h
    · rw [if_pos hxb]
      omega
    · have := ih h
      split <;> omega

theorem predBelow_upper {N : List Nat} {b k : Nat}
    (h : ∀ x ∈ N, x < b → x ≤ k) : predBelow b N ≤ k := by
  induction N with
  | nil => simp [predBelow]
  | cons y ys ih =>
    have h' := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    rw [predBelow]
    split
    · next hy =>
      have := h y (by simp) hy
      omega
    · exact h'

theorem predBelow_spec {N : List Nat} {b : Nat} (h : ∃ x ∈ N, x < b) :
    predBelow b N ∈ N ∧ predBelow b N < b ∧
      ∀ x ∈ N, x < b → x ≤ predBelow b N := by
  refine ⟨?_, ?_, fun _ hx hxb ↦ predBelow_bound hx hxb⟩
  · induction N with
    | nil => simp at h
    | cons y ys ih =>
      by_cases he : ∃ x ∈ ys, x < b
      · have hm := ih he
        rw [predBelow]
        split
        · rcases Nat.le_total y (predBelow b ys) with hy | hy
          · rw [Nat.max_eq_right hy]
            exact List.mem_cons_of_mem _ hm
          · rw [Nat.max_eq_left hy]
            simp
        · exact List.mem_cons_of_mem _ hm
      · have hy : y < b := by
          obtain ⟨x,hx,hb⟩ := h
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hb
          · exact (he ⟨x,hx,hb⟩).elim
        have hp : predBelow b ys ≤ y :=
          predBelow_upper fun x hx hxb ↦ (he ⟨x,hx,hxb⟩).elim
        simp [predBelow,hy,Nat.max_eq_left hp]
  · obtain ⟨x,_,hx⟩ := h
    have h' : predBelow b N ≤ b - 1 := predBelow_upper fun _ _ hl ↦ by omega
    omega

/-- The actual mathematical strict predecessor exists for every changed input. -/
theorem update_spec {m p b : Nat} {xs : List Nat}
    (hs : (m :: xs).Pairwise (· < ·)) (hb : b ∈ xs) (hp : b ≤ p) :
    update (m :: xs) p b ∈ m :: xs ∧ update (m :: xs) p b < b ∧
      ∀ x ∈ m :: xs, x < b → x ≤ update (m :: xs) p b := by
  simp only [update, if_pos hp]
  exact predBelow_spec ⟨m, by simp, (List.pairwise_cons.mp hs).1 b hb⟩

/-- In increasing order, deletion of the minimum is changed to deletion of p. -/
theorem update_map {m p : Nat} {xs : List Nat}
    (hs : (m :: xs).Pairwise (· < ·)) (hp : p ∈ m :: xs) :
    xs.map (update (m :: xs) p) = (m :: xs).erase p := by
  induction xs generalizing m with
  | nil =>
    have e : p = m := by simpa using hp
    simp [e]
  | cons b ys ih =>
    obtain ⟨hlt,htail⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hp with rfl | hmem
    · rw [List.erase_cons_head]
      have hid : (b :: ys).map (update (p :: b :: ys) p) = (b :: ys).map id := by
        apply List.map_congr_left
        intro x hx
        simp [update, Nat.not_le.mpr (hlt x hx)]
      simpa using hid
    · have hmb := hlt b (by simp)
      have hmp := hlt p hmem
      have hby := (List.pairwise_cons.mp htail).1
      have hbp : b ≤ p := by
        rcases List.mem_cons.mp hmem with rfl | hy
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (hby p hy)
      have hfirst : update (m :: b :: ys) p b = m := by
        have hub : predBelow b (b :: ys) ≤ m := by
          apply predBelow_upper
          intro x hx hxb
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := hby x hx
            omega
        rw [update, if_pos hbp, predBelow, if_pos hmb, Nat.max_eq_left hub]
      have hrest : ys.map (update (m :: b :: ys) p) = ys.map (update (b :: ys) p) := by
        apply List.map_congr_left
        intro x hx
        have hbx := hby x hx
        have hmx : m < x := by omega
        have hlow : m ≤ predBelow x (b :: ys) :=
          Nat.le_trans (Nat.le_of_lt hmb) (predBelow_bound (by simp) hbx)
        unfold update
        rw [predBelow, if_pos hmx, Nat.max_eq_right hlow]
      have hne : ¬(m == p) = true := by simp [Nat.ne_of_lt hmp]
      rw [List.map_cons,hfirst,hrest,ih htail hmem,List.erase_cons_tail hne]

/-- The entire output is strictly increasing, has no repetitions, and exhausts N except p. -/
theorem update_ordered {m p : Nat} {xs : List Nat}
    (hs : (m :: xs).Pairwise (· < ·)) (hp : p ∈ m :: xs) :
    let out := xs.map (update (m :: xs) p)
    out.Pairwise (· < ·) ∧ out.Nodup ∧ (∀ y, y ∈ out ↔ y ≠ p ∧ y ∈ m :: xs) := by
  have hn : (m :: xs).Nodup := hs.imp (fun h ↦ Nat.ne_of_lt h)
  dsimp only
  rw [update_map hs hp]
  exact ⟨hs.erase p, hn.erase p, fun _ ↦ hn.mem_erase_iff⟩

theorem map_inj_of_nodup {f : Nat → Nat} {xs : List Nat}
    (h : (xs.map f).Nodup) {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs)
    (he : f x = f y) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hxl <;> rcases List.mem_cons.mp hy with rfl | hyl
    · rfl
    · exact (h.1 (List.mem_map.mpr ⟨y,hyl,he.symm⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨x,hxl,he⟩)).elim
    · exact ih h.2 hxl hyl

/-- Every target letter different from the pivot has a unique source after dropping m. -/
theorem update_unique {m p y : Nat} {xs : List Nat}
    (hs : (m :: xs).Pairwise (· < ·)) (hp : p ∈ m :: xs)
    (hy : y ∈ m :: xs) (hne : y ≠ p) :
    ∃ b ∈ xs, update (m :: xs) p b = y ∧ ∀ c ∈ xs, update (m :: xs) p c = y → c = b := by
  obtain ⟨_,hn,hcover⟩ := update_ordered hs hp
  obtain ⟨b,hb,he⟩ := List.mem_map.mp ((hcover y).mpr ⟨hne,hy⟩)
  exact ⟨b,hb,he,fun _ hc h ↦ map_inj_of_nodup hn hc hb (h.trans he.symm)⟩

/-- An update never increases its input, including for the totalization at zero. -/
theorem update_le (N : List Nat) (p b : Nat) : update N p b ≤ b := by
  unfold update
  split
  · exact predBelow_upper fun _ _ h ↦ Nat.le_of_lt h
  · exact Nat.le_refl _

/-- Joint monotonicity in the input and the available non-top set, for a fixed pivot. -/
theorem update_mono {N M : List Nat} {p b c : Nat}
    (hNM : ∀ x ∈ N, x ∈ M) (hbc : b ≤ c) : update N p b ≤ update M p c := by
  by_cases hc : c ≤ p
  · rw [update, if_pos (Nat.le_trans hbc hc), update, if_pos hc]
    exact predBelow_upper fun x hx h ↦ predBelow_bound (hNM x hx) (Nat.lt_of_lt_of_le h hbc)
  · have he : update M p c = c := if_neg hc
    rw [he]
    exact Nat.le_trans (update_le N p b) hbc

/-- Each entry records the unchanged first letter and the non-top list of one block. -/
abbrev Step := Nat × List Nat

/-- Pairwise extension of the available lists along the same left-record scan. -/
inductive Enlarges : List Step → List Step → Prop
  | nil : Enlarges [] []
  | cons {p : Nat} {N M : List Nat} {s t : List Step}
      (h : ∀ x ∈ N, x ∈ M) (rest : Enlarges s t) :
      Enlarges ((p,N) :: s) ((p,M) :: t)

/-- Accumulate the rewrites in the order in which the left records are encountered. -/
def scan (s : List Step) (b : Nat) : Nat :=
  s.foldl (fun z step ↦ update step.2 step.1 z) b

theorem scan_bounds {s t : List Step} (h : Enlarges s t) {b c : Nat} (hbc : b ≤ c) :
    scan s b ≤ scan t c ∧ scan t c ≤ c := by
  induction h generalizing b c with
  | nil => exact ⟨hbc,Nat.le_refl _⟩
  | @cons p N M s t hNM _ ih =>
    obtain ⟨hl,hu⟩ := ih (update_mono (p := p) hNM hbc)
    exact ⟨hl,Nat.le_trans hu (update_le M p c)⟩

/-- Section 7 interval bound for equal initial minima and enlarged right-hand blocks. -/
theorem prefix_bounds {s t : List Step} (h : Enlarges s t) (b : Nat) :
    scan s b ≤ scan t b ∧ scan t b ≤ b :=
  scan_bounds h (Nat.le_refl b)

/-- Order and repetition of candidates do not matter. This allows raw lists in a scan
and their strictly sorted versions in the deletion lemma. -/
theorem update_ext {N M : List Nat} (h : ∀ x, x ∈ N ↔ x ∈ M) (p b : Nat) :
    update N p b = update M p b := by
  exact Nat.le_antisymm
    (update_mono (fun x hx ↦ (h x).mp hx) (Nat.le_refl _))
    (update_mono (fun x hx ↦ (h x).mpr hx) (Nat.le_refl _))

/-- Non-tops after the first letter of a block, stopping at the first letter ≤ lo.
On distinct letters this is precisely the first letter below lo. -/
def nonTopsAfter (lo prev : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    if lo < x then
      if x ≤ prev then x :: nonTopsAfter lo x xs else nonTopsAfter lo x xs
    else []

theorem nonTopsAfter_append (lo prev : Nat) (xs ys : List Nat) :
    ∀ x ∈ nonTopsAfter lo prev xs, x ∈ nonTopsAfter lo prev (xs ++ ys) := by
  induction xs generalizing prev with
  | nil => simp [nonTopsAfter]
  | cons a xs ih =>
    rw [List.cons_append,nonTopsAfter,nonTopsAfter]
    by_cases ha : lo < a
    · rw [if_pos ha,if_pos ha]
      by_cases hc : a ≤ prev
      · rw [if_pos hc,if_pos hc]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · simp
        · exact List.mem_cons_of_mem _ (ih a x hm)
      · rw [if_neg hc,if_neg hc]
        exact ih a
    · simp [ha]

/-- Read leftward from a fixed position. The remaining left part is nearest first.
lo is the running minimum up to the fixed position, cur the letter just visited.
The full suffix after cur is right. The lower bound is inclusive. -/
def recordsFrom (lower : Nat) : List Nat → Nat → Nat → List Nat → List Step
  | [], _, _, _ => []
  | x :: xs, lo, cur, right =>
    if x < lo then
      if x < lower then []
      else (cur,cur :: nonTopsAfter x cur right) :: recordsFrom lower xs x x (cur :: right)
    else recordsFrom lower xs lo x (cur :: right)

/-- Appending to a word only enlarges the non-top lists. Pivots and step count are fixed. -/
theorem recordsFrom_append (lower : Nat) (left : List Nat) (lo cur : Nat)
    (right extra : List Nat) :
    Enlarges (recordsFrom lower left lo cur right)
      (recordsFrom lower left lo cur (right ++ extra)) := by
  induction left generalizing lo cur right with
  | nil => exact .nil
  | cons x xs ih =>
    rw [recordsFrom,recordsFrom]
    by_cases hx : x < lo
    · rw [if_pos hx,if_pos hx]
      by_cases hl : x < lower
      · rw [if_pos hl,if_pos hl]
        exact .nil
      · rw [if_neg hl,if_neg hl]
        apply Enlarges.cons _ (ih x x (cur :: right))
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hm
        · simp
        · exact List.mem_cons_of_mem _ (nonTopsAfter_append x cur right extra a hm)
    · rw [if_neg hx,if_neg hx]
      exact ih lo x (cur :: right)

/-- Start with the immediate left neighbor y of a descent to a and scan its left run. -/
def leftMinimum (a y : Nat) : List Nat → Nat
  | [] => y
  | z :: zs => if a < z then min y (leftMinimum a z zs) else y

/-- At a descent y > a of reverse(left) ++ [y,a] ++ right, use lower = 0 for b_i. -/
def markAt (lower y a : Nat) (left right : List Nat) : Nat :=
  scan (recordsFrom lower (y :: left) a a right) (leftMinimum a y left)

/-- Section 7, now for actual letters with no abstract extension assumption.
The scan is totalized at missing predecessors. Its interval bound holds
without the descent and avoidance hypotheses. -/
theorem markAt_append (lower y a : Nat) (left right extra : List Nat) :
    markAt lower y a left right ≤ markAt lower y a left (right ++ extra) ∧
    markAt lower y a left (right ++ extra) ≤ leftMinimum a y left :=
  prefix_bounds (recordsFrom_append lower (y :: left) a a right extra) _

/-- Every invoked maximum has a witness, with the current value threaded through the scan. -/
def Defined : List Step → Nat → Prop
  | [], _ => True
  | (p,N) :: tail, b =>
    (b ≤ p → ∃ z ∈ N, z < b) ∧ Defined tail (update N p b)

/-- The minimum of the scanned portion is in every block cut at a strictly lower threshold. -/
def MinWitness (lo cur : Nat) (right : List Nat) : Prop :=
  lo ≤ cur ∧ ∀ cut, cut < lo → lo ∈ cur :: nonTopsAfter cut cur right

theorem MinWitness.start (a : Nat) (right : List Nat) : MinWitness a a right :=
  ⟨Nat.le_refl _,fun _ _ ↦ by simp⟩

theorem MinWitness.extend {lo cur x : Nat} {right : List Nat}
    (hw : MinWitness lo cur right) (hx : lo ≤ x) :
    MinWitness lo x (cur :: right) := by
  obtain ⟨hl,hm⟩ := hw
  refine ⟨hx,?_⟩
  intro cut hc
  have hu := Nat.lt_of_lt_of_le hc hl
  apply List.mem_cons_of_mem
  rw [nonTopsAfter,if_pos hu]
  rcases List.mem_cons.mp (hm cut hc) with h | h
  · subst cur
    simp [hx]
  · split
    · exact List.mem_cons_of_mem _ h
    · exact h

/-- The current value starts above the running minimum. At a new record x the old
minimum supplies a strict predecessor candidate, so the next value is above x. -/
theorem recordsFrom_defined (lower : Nat) (left : List Nat) {lo cur b : Nat}
    {right : List Nat} (hw : MinWitness lo cur right) (hb : lo < b) :
    Defined (recordsFrom lower left lo cur right) b := by
  induction left generalizing lo cur b right with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [recordsFrom]
    by_cases hx : x < lo
    · rw [if_pos hx]
      by_cases hl : x < lower
      · rw [if_pos hl]
        exact True.intro
      · rw [if_neg hl,Defined]
        have hm := hw.2 x hx
        refine ⟨fun _ ↦ ⟨lo,hm,hb⟩,ih (MinWitness.start _ _) ?_⟩
        unfold update
        split
        · exact Nat.lt_of_lt_of_le hx (predBelow_bound hm hb)
        · exact Nat.lt_trans hx hb
    · rw [if_neg hx]
      exact ih (hw.extend (Nat.le_of_not_lt hx)) hb

theorem leftMinimum_gt {a y : Nat} (hy : a < y) (left : List Nat) :
    a < leftMinimum a y left := by
  induction left generalizing y with
  | nil => exact hy
  | cons z zs ih =>
    rw [leftMinimum]
    split
    · next hz =>
      have := ih hz
      omega
    · exact hy

/-- For a genuine descent every rewrite is defined, even without avoidance. -/
theorem markAt_defined (lower : Nat) {y a : Nat} (hy : a < y) (left right : List Nat) :
    Defined (recordsFrom lower (y :: left) a a right) (leftMinimum a y left) :=
  recordsFrom_defined lower _ (MinWitness.start a right) (leftMinimum_gt hy left)

-- Boundary checks for p at the minimum, in the interior, and at the maximum.
example : [5,8,11].map (update [2,5,8,11] 2) = [5,8,11] := by decide
example : [5,8,11].map (update [2,5,8,11] 8) = [2,5,11] := by decide
example : [5,8,11].map (update [2,5,8,11] 11) = [2,5,8] := by decide
-- The third letter of 1423 gives different truncated and global comparisons.
example : markAt 0 4 2 [1] [3] = 2 := by decide
example : markAt 3 4 2 [1] [3] = 4 := by decide
-- A proper extension can strictly raise the lower bound (152 versus 15243).
example : markAt 0 5 2 [1] [] = 2 := by decide
example : markAt 0 5 2 [1] [4,3] = 3 := by decide

end P32.Marks
