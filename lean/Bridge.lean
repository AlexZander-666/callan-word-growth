import Marks
import Word

namespace P32.Marks

open P32.Word

/-- A transparent copy of the single transition of Word.mark.
The next equality is definitional, so any implementation drift is detected. -/
def transition (w : List Nat) (b p : Nat) : Option Nat :=
  if w.getD (p+1) 0 < b then some b else
    let r := rightBlock w p
    let a := tops r
    (r.filter fun c ↦ decide (c < b) && !(a.contains c)).max?

theorem mark_unfold (w : List Nat) (i bound : Nat) :
    mark w i bound = (leftBlock w i).min?.bind fun b ↦
      (leftRecords w i bound).foldlM (transition w) b := rfl

theorem tops_cons (x y : Nat) (xs : List Nat) :
    tops (x :: y :: xs) =
      if x < y then y :: tops (y :: xs) else tops (y :: xs) := by
  rw [tops]
  apply show ∀ (f : List Nat → Option Nat) (tail : List (List Nat)),
      f (x :: y :: xs) = (if x < y then some y else none) →
      tail.filterMap f = tops (y :: xs) →
      ((x :: y :: xs) :: tail).filterMap f =
        (if x < y then y :: tops (y :: xs) else tops (y :: xs)) from by
    intro f tail h t
    rw [List.filterMap_cons,h,t]
    by_cases hc : x < y <;> simp [hc]
  · rfl
  · rfl

theorem tops_subset (a : Nat) (xs : List Nat) :
    ∀ x ∈ tops (a :: xs), x ∈ xs := by
  induction xs generalizing a with
  | nil => exact fun _ h ↦ nomatch h
  | cons y ys ih =>
    rw [tops_cons]
    split
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih y x h)
    · exact fun x h ↦ List.mem_cons_of_mem _ (ih y x h)

def segment (lo : Nat) (xs : List Nat) :=
  xs.takeWhile (fun z ↦ decide (lo ≤ z))

theorem segment_sub (lo : Nat) (xs : List Nat) :
    (segment lo xs).Sublist xs := List.takeWhile_sublist _

theorem nt_mem {lo prev x : Nat} {xs : List Nat}
    (h : xs.Nodup) (hlo : lo ∉ xs) :
    x ∈ nonTopsAfter lo prev xs ↔
      x ∈ segment lo xs ∧ x ∉ tops (prev :: segment lo xs) := by
  induction xs generalizing prev with
  | nil => simp [nonTopsAfter,segment]
  | cons y ys ih =>
    obtain ⟨hy,hn⟩ := List.nodup_cons.mp h
    simp only [List.mem_cons, not_or] at hlo
    rw [nonTopsAfter]
    have hs : segment lo (y :: ys) =
        if lo < y then y :: segment lo ys else [] := by
      simp only [segment,List.takeWhile_cons,decide_eq_true_eq]
      simp only [show lo ≤ y ↔ lo < y by omega]
    rw [hs]
    by_cases hly : lo < y
    · rw [if_pos hly,if_pos hly,tops_cons]
      have hseg : y ∉ segment lo ys := fun e ↦ hy ((segment_sub lo ys).subset e)
      have ht : y ∉ tops (y :: segment lo ys) := fun e ↦ hseg (tops_subset y _ _ e)
      by_cases he : x = y
      · subst x
        simp only [List.mem_cons]
        split <;> split <;> simp_all <;> omega
      · by_cases hpy : prev < y
        · simp [hpy,Nat.not_le.mpr hpy,he,ih hn hlo.2]
        · simp [hpy,Nat.le_of_not_lt hpy,he,ih hn hlo.2]
    · simp [hly]

theorem candidates_mem {lo cur x b : Nat} {xs : List Nat}
    (h : (cur :: xs).Nodup) (hlo : lo ∉ xs) :
    let r := cur :: segment lo xs
    x ∈ r.filter (fun c ↦ decide (c < b) && !((tops r).contains c)) ↔
      x ∈ cur :: nonTopsAfter lo cur xs ∧ x < b := by
  obtain ⟨hcur,hn⟩ := List.nodup_cons.mp h
  have ht : cur ∉ tops (cur :: segment lo xs) :=
    fun e ↦ hcur ((segment_sub lo xs).subset (tops_subset cur _ _ e))
  simp only [List.mem_filter,List.mem_cons,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',nt_mem hn hlo]
  by_cases he : x = cur
  · subst x
    simp [ht]
  · simp [he,and_comm,and_left_comm]

theorem transition_eq {lo cur b p : Nat} {xs w : List Nat}
    (h0 : w.getD p 0 = lo) (h1 : w.getD (p+1) 0 = cur)
    (hd : w.drop (p+1) = cur :: xs)
    (h : (cur :: xs).Nodup) (hlo : lo ∉ xs) (hl : lo < cur)
    (hv : b ≤ cur → ∃ z ∈ cur :: nonTopsAfter lo cur xs, z < b) :
    transition w b p = some (update (cur :: nonTopsAfter lo cur xs) cur b) := by
  have hr : rightBlock w p = cur :: segment lo xs := by
    rw [rightBlock,h0,hd,List.takeWhile_cons]
    simp [Nat.le_of_lt hl,segment]
  unfold transition update
  rw [h1]
  by_cases he : cur < b
  · simp [he,Nat.not_le.mpr he]
  · have hle := Nat.le_of_not_lt he
    rw [if_neg he,if_pos hle,hr]
    obtain ⟨hm,hlt,hub⟩ := predBelow_spec (hv hle)
    rw [List.max?_eq_some_iff]
    refine ⟨(candidates_mem h hlo).mpr ⟨hm,hlt⟩,?_⟩
    intro z hz
    obtain ⟨hz',hzb⟩ := (candidates_mem h hlo).mp hz
    exact hub z hz' hzb

theorem left_min {y a : Nat} (hy : a < y) (left : List Nat) :
    ((y :: left).takeWhile (fun x ↦ decide (a < x))).min? = some (leftMinimum a y left) := by
  induction left generalizing y with
  | nil => simp [hy,leftMinimum]
  | cons z zs ih =>
    rw [List.takeWhile_cons,if_pos (decide_eq_true hy),List.min?_cons,leftMinimum]
    by_cases hz : a < z
    · rw [ih hz,if_pos hz]
      rfl
    · simp [hz]

theorem get_head (l : List Nat) (x : Nat) (r : List Nat) :
    (l ++ x :: r).getD l.length 0 = x := by
  simp [List.getD]

theorem initial_min {y a : Nat} (hy : a < y) (left right : List Nat) :
    (leftBlock ((y :: left).reverse ++ a :: right) (y :: left).length).min? =
      some (leftMinimum a y left) := by
  have hl := List.length_reverse (as := y :: left)
  have ha := get_head (y :: left).reverse a right
  rw [hl] at ha
  rw [leftBlock,ha,List.take_left' hl,List.reverse_reverse]
  simpa only [List.min?_eq_some_iff,List.mem_reverse] using left_min hy left

/-- Same index test as leftRecords, with a varying number of indices left to inspect. -/
def indices (w : List Nat) (i lower n : Nat) : List Nat :=
  ((List.range n).reverse.filter fun p ↦
    ((w.drop (p+1)).take (i-p)).all fun x ↦ decide (w.getD p 0 < x)).takeWhile
      fun p ↦ decide (lower ≤ w.getD p 0)

theorem indices_succ {w mid suffix : List Nat} {i n x lo : Nat}
    (lower : Nat) (h0 : w.getD n 0 = x) (hd : w.drop (n+1) = mid ++ suffix)
    (hi : i - n = mid.length)
    (hm : lo ∈ mid) (hl : ∀ z ∈ mid, lo ≤ z) :
    indices w i lower (n+1) =
      if x < lo then
        if x < lower then [] else n :: indices w i lower n
      else indices w i lower n := by
  have test : (((w.drop (n+1)).take (i-n)).all fun z ↦ decide (w.getD n 0 < z)) = true ↔
      x < lo := by
    rw [h0,hd,hi,List.take_left,List.all_eq_true]
    simp only [decide_eq_true_eq]
    exact ⟨fun h ↦ h _ hm,fun h z hz ↦ Nat.lt_of_lt_of_le h (hl z hz)⟩
  unfold indices
  rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.filter_cons]
  by_cases hx : x < lo
  · rw [if_pos (test.mpr hx),if_pos hx,List.takeWhile_cons,h0]
    by_cases hb : x < lower
    · simp [hb,Nat.not_le.mpr hb]
    · simp [hb,Nat.le_of_not_lt hb]
  · rw [if_neg (fun h ↦ hx (test.mp h)),if_neg hx]

/-- The word is split at the current left scan position. The segment from cur to
the queried descent bottom (inclusive) is cur :: middle, with minimum lo. -/
theorem fold_scan (w : List Nat) (i lower : Nat) (hw : w.Nodup)
    (left middle suffix : List Nat) (cur lo b : Nat)
    (he : w = left.reverse ++ cur :: (middle ++ suffix))
    (hi : i = left.length + middle.length)
    (hm : lo ∈ cur :: middle) (hl : ∀ z ∈ cur :: middle, lo ≤ z)
    (hv : Defined (recordsFrom lower left lo cur (middle ++ suffix)) b) :
    (indices w i lower left.length).foldlM (transition w) b =
      some (scan (recordsFrom lower left lo cur (middle ++ suffix)) b) := by
  induction left generalizing middle cur lo b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at he
    rw [List.length_cons] at hi ⊢
    have h0 : w.getD xs.length 0 = x := by
      rw [he,← List.length_reverse (as := xs), get_head]
    have h1 : w.getD (xs.length+1) 0 = cur := by
      rw [he]
      simp [List.getD]
    have hd : w.drop (xs.length+1) = (cur :: middle) ++ suffix := by
      rw [he,← List.length_reverse (as := xs),← List.drop_drop,List.drop_left]
      rfl
    have hlen : i - xs.length = (cur :: middle).length := by
      rw [List.length_cons]
      omega
    have hi' : i = xs.length + (cur :: middle).length := by
      rw [List.length_cons]
      omega
    rw [indices_succ lower h0 hd hlen hm hl,recordsFrom]
    rw [recordsFrom] at hv
    by_cases hx : x < lo
    · rw [if_pos hx,if_pos hx]
      rw [if_pos hx] at hv
      by_cases hb : x < lower
      · rw [if_pos hb,if_pos hb]
        rfl
      · rw [if_neg hb,if_neg hb]
        rw [if_neg hb,Defined] at hv
        have hn := hw
        rw [he,List.nodup_append] at hn
        obtain ⟨hnx,hnt⟩ := List.nodup_cons.mp hn.2.1
        have hxc := Nat.lt_of_lt_of_le hx (hl cur (by simp))
        have hnm : x ∉ middle ++ suffix := fun h ↦ hnx (List.mem_cons_of_mem _ h)
        have hstep := transition_eq h0 h1 hd hnt hnm hxc hv.1
        have hnew : ∀ z ∈ x :: cur :: middle, x ≤ z := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_of_lt hx) (hl z hz)
        rw [List.foldlM_cons,hstep]
        exact ih (cur :: middle) x x _ he hi' (by simp) hnew hv.2
    · rw [if_neg hx,if_neg hx]
      rw [if_neg hx] at hv
      have hnew : ∀ z ∈ x :: cur :: middle, lo ≤ z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Nat.le_of_not_lt hx
        · exact hl z hz
      exact ih (cur :: middle) x lo b he hi' (List.mem_cons_of_mem _ hm) hnew hv

/-- The two implementations agree at every descent, including any truncated query. -/
theorem mark_eq_markAt (left right : List Nat) {a y : Nat} (hy : a < y)
    (hw : ((y :: left).reverse ++ a :: right).Nodup) (lower : Nat) :
    mark ((y :: left).reverse ++ a :: right) (left.length + 1) lower =
      some (markAt lower y a left right) := by
  have hm := initial_min hy left right
  rw [List.length_cons] at hm
  rw [mark_unfold,hm]
  exact fold_scan _ _ lower hw (y :: left) [] right a a (leftMinimum a y left)
    rfl rfl (by simp) (by simp) (markAt_defined lower hy left right)

theorem split_descent {w : List Nat} {i : Nat} (hi : i ∈ descents w) :
    w.getD i 0 < w.getD (i-1) 0 ∧
    (w.getD (i-1) 0 :: (w.take (i-1)).reverse).reverse ++
      w.getD i 0 :: w.drop (i+1) = w ∧ (w.take (i-1)).reverse.length + 1 = i := by
  obtain ⟨hr,hdec⟩ := List.mem_filter.mp hi
  have hd : w.getD i 0 < w.getD (i-1) 0 := of_decide_eq_true hdec
  obtain ⟨k,hk,hki⟩ := List.mem_range'.mp hr
  rw [Nat.one_mul] at hki
  have hiw : i < w.length := by omega
  have hyw : i - 1 < w.length := by omega
  have hword : (w.getD (i-1) 0 :: (w.take (i-1)).reverse).reverse ++
      w.getD i 0 :: w.drop (i+1) = w := by
    rw [List.reverse_cons,List.reverse_reverse]
    simp only [List.getD,List.getElem?_eq_getElem hyw,List.getElem?_eq_getElem hiw,
      Option.getD_some]
    rw [← List.take_succ_eq_append_getElem hyw,show i - 1 + 1 = i by omega,
      List.getElem_cons_drop hiw,List.take_append_drop]
  have hlen : (w.take (i-1)).reverse.length + 1 = i := by
    rw [List.length_reverse,List.length_take]
    omega
  exact ⟨hd,hword,hlen⟩

/-- Index form for the actual filter in Word. No assumption on avoidance,
positivity or the length is needed beyond distinctness and the descent. -/
theorem mark_of_descent {w : List Nat} {i : Nat} (hw : w.Nodup) (hi : i ∈ descents w)
    (lower : Nat) :
    mark w i lower = some (markAt lower (w.getD (i-1) 0) (w.getD i 0)
      (w.take (i-1)).reverse (w.drop (i+1))) := by
  obtain ⟨hd,hword,hlen⟩ := split_descent hi
  have he := mark_eq_markAt (w.take (i-1)).reverse (w.drop (i+1)) hd
    (by rw [hword]; exact hw) lower
  rwa [hword,hlen] at he

theorem mark_some_of_descent {w : List Nat} {i : Nat} (hw : w.Nodup)
    (hi : i ∈ descents w) (lower : Nat) : ∃ b, mark w i lower = some b :=
  ⟨_,mark_of_descent hw hi lower⟩

/-- Both runs of Word.mark are defined and satisfy the interval bound of the word-rule paper. -/
theorem word_mark_append (left right extra : List Nat) {a y : Nat} (hy : a < y)
    (hw : (((y :: left).reverse ++ a :: right) ++ extra).Nodup) (lower : Nat) :
    ∃ b c, mark ((y :: left).reverse ++ a :: right) (left.length+1) lower = some b ∧
      mark (((y :: left).reverse ++ a :: right) ++ extra) (left.length+1) lower = some c ∧
      b ≤ c ∧ c ≤ leftMinimum a y left := by
  have hpre := (List.nodup_append.mp hw).1
  rw [List.append_assoc,List.cons_append] at hw ⊢
  exact ⟨_,_,mark_eq_markAt left right hy hpre lower,
    mark_eq_markAt left (right ++ extra) hy hw lower,markAt_append lower y a left right extra⟩

/-- Prefix test in the Word interface, with the upper endpoint read from Word.leftBlock. -/
theorem mark_bounds_of_descent {w extra : List Nat} {i : Nat}
    (hw : (w ++ extra).Nodup) (hi : i ∈ descents w) (lower : Nat) :
    ∃ b c d, mark w i lower = some b ∧ mark (w ++ extra) i lower = some c ∧
      (leftBlock w i).min? = some d ∧ b ≤ c ∧ c ≤ d := by
  obtain ⟨hd,hword,hlen⟩ := split_descent hi
  have hb := word_mark_append (w.take (i-1)).reverse (w.drop (i+1)) extra hd
    (by rw [hword]; exact hw) lower
  have hm := initial_min hd (w.take (i-1)).reverse (w.drop (i+1))
  rw [List.length_cons,hword,hlen] at hm
  rw [hword,hlen] at hb
  obtain ⟨b,c,hb,hc,hbc,hcd⟩ := hb
  exact ⟨b,c,_,hb,hc,hm,hbc,hcd⟩

end P32.Marks
