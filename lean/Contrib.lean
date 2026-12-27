import Bridge
import MinCut

/-!
Section 5, word-side recurrence for individual contributions and their sums.
The cut position is u.length. Positions in v are translated by u.length + 1.
No assumption about a forest, avoidance, or the density of the alphabet is needed.
-/

namespace P32.Contrib
open Word Marks MinCut

structure Cut (u v : List Nat) (m : Nat) : Prop where
  nd : (u ++ m :: v).Nodup
  left : ∀ x ∈ u, m < x
  right : ∀ x ∈ v, m < x

variable {u v w : List Nat} {m i j : Nat}

theorem Cut.ndL (c : Cut u v m) : u.Nodup := (List.nodup_append.mp c.nd).1
theorem Cut.ndR (c : Cut u v m) : v.Nodup :=
  (List.nodup_cons.mp (List.nodup_append.mp c.nd).2.1).2

theorem descent_iff : i ∈ descents w ↔ 0 < i ∧ i < w.length ∧ w.getD i 0 < w.getD (i-1) 0 := by
  simp only [descents, List.mem_filter, List.mem_range', decide_eq_true_eq, Nat.one_mul]
  constructor
  · rintro ⟨⟨t, ht, he⟩, hd⟩
    exact ⟨by omega, by omega, hd⟩
  · rintro ⟨hi, hl, hd⟩
    exact ⟨⟨i-1, by omega, by omega⟩, hd⟩

theorem letter_mem (hi : i < w.length) : w.getD i 0 ∈ w := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem pointed (hi : 0 < i) (hl : i < w.length) :
    (w.take (i-1)) ++ w.getD (i-1) 0 :: w.getD i 0 :: w.drop (i+1) = w := by
  have h : i-1 < w.length := by omega
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hl, List.getElem?_eq_getElem h, Option.getD_some]
  rw [List.getElem_cons_drop hl, ← List.singleton_append, ← List.append_assoc,
    ← List.take_succ_eq_append_getElem h, show i-1+1 = i by omega, List.take_append_drop]

theorem descent_or_rise (nd : w.Nodup) (hi : 0 < i) (hl : i < w.length)
    (hn : ¬w.getD (i-1) 0 < w.getD i 0) : i ∈ descents w := by
  have hh := nd
  rw [← pointed hi hl] at hh
  have ne : w.getD (i-1) 0 ≠ w.getD i 0 := by
    intro he
    exact (List.nodup_cons.mp (List.nodup_append.mp hh).2.1).1 (by rw [he]; simp)
  exact descent_iff.mpr ⟨hi, hl, by omega⟩

theorem getL (v : List Nat) (hi : i < u.length) :
    (u ++ v).getD i 0 = u.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getR (u v : List Nat) (m i : Nat) :
    (u ++ m :: v).getD (u.length+1+i) 0 = v.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [show u.length + 1 + i - u.length = i+1 by omega, List.getD_eq_getElem?_getD]

theorem getPrevR (u v : List Nat) (m : Nat) (hi : 0 < i) :
    (u ++ m :: v).getD (u.length+1+i-1) 0 = v.getD (i-1) 0 := by
  rw [show u.length+1+i-1 = u.length+1+(i-1) by omega, getR]

theorem getCut (u v : List Nat) (m : Nat) : (u ++ m :: v).getD u.length 0 = m := by
  simp [List.getD_eq_getElem?_getD]

theorem dropR (u v : List Nat) (m i : Nat) :
    (u ++ m :: v).drop (u.length+1+i) = v.drop i := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
  simp [show u.length+1+i-u.length = i+1 by omega]

theorem mark_left (c : Cut u v m) (hi : i ∈ descents u) (s : Nat) :
    mark (u ++ m :: v) i s = mark u i s := by
  obtain ⟨h0, hl, hd⟩ := descent_iff.mp hi
  have hh : i ∈ descents (u ++ m :: v) :=
    descent_iff.mpr ⟨h0, by simp; omega, by rw [getL _ hl, getL _ (by omega)]; exact hd⟩
  rw [mark_of_descent c.nd hh, mark_of_descent c.ndL hi, getL _ hl, getL _ (by omega),
    List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  apply congrArg some
  apply markAt_left
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact c.left _ (letter_mem (by omega))
  · exact c.left _ (List.mem_of_mem_take (List.mem_reverse.mp hx))

theorem mark_right (c : Cut u v m) (hi : i ∈ descents v) (s : Nat) :
    mark (u ++ m :: v) (u.length+1+i) s =
      if m < s then mark v i s
      else (mark v i s).map (update (nonTops v) (v.getD 0 0)) := by
  obtain ⟨h0, hl, hd⟩ := descent_iff.mp hi
  have hh : u.length+1+i ∈ descents (u ++ m :: v) :=
    descent_iff.mpr ⟨by omega, by simp; omega, by rw [getR, getPrevR _ _ _ h0]; exact hd⟩
  rw [mark_of_descent c.nd hh, mark_of_descent c.ndR hi, getR, getPrevR _ _ _ h0,
    show u.length+1+i+1 = u.length+1+(i+1) by omega, dropR]
  have het : (u ++ m :: v).take (u.length+1+i-1) = u ++ m :: v.take (i-1) := by
    rw [List.take_append, List.take_of_length_le (by omega),
      show u.length+1+i-1-u.length = i-1+1 by omega]
    rfl
  rw [het, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  have he : (v.take (i-1)).reverse.reverse ++ v.getD (i-1) 0 :: v.getD i 0 :: v.drop (i+1) = v := by
    rw [List.reverse_reverse, pointed h0 hl]
  cases v with
  | nil => simp at hl
  | cons p r =>
    rw [right_recurrence _ _ _ _ _ _ _ _ _ he c.ndR c.left c.right]
    split <;> rfl

theorem records_low (s lo cur : Nat) (left r : List Nat)
    (h : ∀ x ∈ left, s ≤ x) :
    recordsFrom s left lo cur r = recordsFrom 0 left lo cur r := by
  induction left generalizing lo cur r with
  | nil => rfl
  | cons a l ih =>
    have ha := Nat.not_lt_of_ge (h a (.head _))
    have ht : ∀ x ∈ l, s ≤ x := fun x hx ↦ h x (.tail _ hx)
    rw [recordsFrom, recordsFrom]
    simp only [ha, Nat.not_lt_zero, ↓reduceIte, ih _ _ _ ht]

theorem mark_low (nd : w.Nodup) (hi : i ∈ descents w) {s : Nat}
    (h : ∀ x ∈ w, s ≤ x) : mark w i s = mark w i 0 := by
  obtain ⟨h0, hl, _⟩ := descent_iff.mp hi
  rw [mark_of_descent nd hi, mark_of_descent nd hi, markAt, markAt, records_low s]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h _ (letter_mem (by omega))
  · exact h _ (List.mem_of_mem_take (List.mem_reverse.mp hx))

theorem mark_cut (c : Cut u v m) (hi : u.length ∈ descents (u ++ m :: v)) (s : Nat) :
    mark (u ++ m :: v) u.length s = u.min? := by
  obtain ⟨h0, _, _⟩ := descent_iff.mp hi
  have hl : u.length - 1 < u.length := by omega
  rw [mark_of_descent c.nd hi, getL _ hl, getCut, List.take_append_of_le_length (by omega)]
  have he : (u.take (u.length-1)).reverse.reverse ++ [u.getD (u.length-1) 0] = u := by
    rw [List.reverse_reverse, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl,
      Option.getD_some, ← List.take_succ_eq_append_getElem hl,
      show u.length-1+1=u.length by omega, List.take_length]
  have hh := markAt_cut s (u.getD (u.length-1) 0) m (u.take (u.length-1)).reverse
    ((u ++ m :: v).drop (u.length+1)) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact c.left _ (letter_mem hl)
      · exact c.left _ (List.mem_of_mem_take (List.mem_reverse.mp hx)))
  rw [he] at hh
  exact hh.symm

theorem widthL (u v : List Nat) (m : Nat) (hi : i < u.length) :
    width (u ++ m :: v) i = width u i := by
  simp only [width, leftBlock, List.take_append_of_le_length (Nat.le_of_lt hi), getL _ hi]

theorem widthR (c : Cut u v m) (hi : i < v.length) :
    width (u ++ m :: v) (u.length+1+i) = width v i := by
  have ha := c.right _ (letter_mem hi)
  have he := width_right u (v.take i) (v.drop (i+1)) _ m ha
  have hv : v.take i ++ v.getD i 0 :: v.drop (i+1) = v := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem_cons_drop hi]
  rw [List.append_assoc, hv, List.length_append, List.length_append, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hi)] at he
  simpa using he

theorem contribution_left (c : Cut u v m) (hi : i ∈ descents u) (hij : i < j)
    (hj : j < u.length) :
    contribution (u ++ m :: v) i j = contribution u i j := by
  have he : ((u ++ m :: v).drop i).take (j+1-i) = (u.drop i).take (j+1-i) := by
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  simp only [contribution, he, getL _ hj, getL _ (by omega : j-1 < u.length),
    mark_left c hi, widthL _ _ _ hj]
  by_cases hr : u.getD (j-1) 0 < u.getD j 0
  · simp only [if_pos hr]
  · simp only [mark_left c (descent_or_rise c.ndL (by omega) hj hr)]

theorem contribution_right (c : Cut u v m) (hi : i ∈ descents v) (hij : i < j)
    (hj : j < v.length) :
    contribution (u ++ m :: v) (u.length+1+i) (u.length+1+j) = contribution v i j := by
  have hlen : ((v.drop i).take (j+1-i)).length > 0 := by
    rw [List.length_take, List.length_drop]
    omega
  cases he : ((v.drop i).take (j+1-i)).min? with
  | none =>
    rw [List.min?_eq_none_iff.mp he] at hlen
    contradiction
  | some z =>
    have hz := c.right z (List.mem_of_mem_drop (List.mem_of_mem_take
      (List.min?_eq_some_iff.mp he).1))
    have ht := Nat.lt_trans hz (Nat.lt_succ_self z)
    simp only [contribution, dropR, getR, getPrevR _ _ _ (by omega : 0 < j),
      show u.length+1+j+1-(u.length+1+i) = j+1-i by omega, he,
      mark_right c hi, widthR c hj]
    by_cases hr : v.getD (j-1) 0 < v.getD j 0
    · simp [hr, -List.getD_eq_getElem?_getD, ht]
    · simp [ht, mark_right c (descent_or_rise c.ndR (by omega) hj hr), hz]

theorem cross_min (c : Cut u v m) (hi : i ≤ u.length) (hj : u.length ≤ j) :
    (((u ++ m :: v).drop i).take (j+1-i)).min? = some m := by
  apply List.min?_eq_some_iff.mpr
  constructor
  · rw [List.drop_append_of_le_length hi, List.take_append, List.length_drop,
      show j+1-i-(u.length-i) = (j-u.length)+1 by omega, List.take_succ_cons]
    simp
  · intro x hx
    have hm := List.mem_of_mem_drop (List.mem_of_mem_take hx)
    rcases List.mem_append.mp hm with hu | hv
    · exact Nat.le_of_lt (c.left x hu)
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (c.right x hv)

theorem contribution_cut (c : Cut u v m) (hi : i ≤ u.length) :
    contribution (u ++ m :: v) i u.length = some 0 := by
  rw [contribution, cross_min c hi (Nat.le_refl _), getCut]
  simp

/-- Weight in the right word after the update. A leaf contributes one, and
an internal label contributes one minus its width. Both require a label above t. -/
def weight (v : List Nat) (t j : Nat) : Option Int :=
  if j = 0 ∨ v.getD (j-1) 0 < v.getD j 0 then some (if t < v.getD j 0 then 1 else 0)
  else do
    let b ← mark v j 0
    let b' := update (nonTops v) (v.getD 0 0) b
    return if t < b' then 1 - (width v j : Int) else 0

theorem contribution_cross (c : Cut u v m) (hi : i ≤ u.length) (hj : j < v.length)
    {t : Nat} (ht : mark (u ++ m :: v) i (m+1) = some t) :
    contribution (u ++ m :: v) i (u.length+1+j) = weight v t j := by
  have hx := c.right _ (letter_mem hj)
  have hne : m ≠ v.getD j 0 := Nat.ne_of_lt hx
  rw [contribution, cross_min c hi (by omega), getR]
  cases j with
  | zero =>
    rw [show u.length+1+0-1 = u.length by omega, getCut]
    simp [weight, -List.getD_eq_getElem?_getD, ht, hx, hne]
  | succ j =>
    rw [getPrevR _ _ _ (by omega)]
    by_cases hr : v.getD (j+1-1) 0 < v.getD (j+1) 0
    · simp only [Nat.add_sub_cancel] at hr
      simp [weight, -List.getD_eq_getElem?_getD, ht, hne, hr]
    · have hd := descent_or_rise c.ndR (by omega) hj hr
      have hz := mark_low c.ndR hd (s := m) (fun x hm ↦ Nat.le_of_lt (c.right x hm))
      simp only [Nat.add_sub_cancel] at hr
      simp [weight, -List.getD_eq_getElem?_getD, ht, hne, hr, mark_right c hd, hz, widthR c hj]
      cases mark v (j+1) 0 <;> rfl

theorem mark_cross_left (c : Cut u v m) (hi : i ∈ descents u) :
    mark (u ++ m :: v) i (m+1) = mark u i 0 := by
  rw [mark_left c hi, mark_low c.ndL hi c.left]

theorem mark_cross_cut (c : Cut u v m) (hu : u ≠ []) :
    mark (u ++ m :: v) u.length (m+1) = u.min? := by
  apply mark_cut c
  have h0 := List.length_pos_iff.mpr hu
  have hl : u.length-1 < u.length := by omega
  apply descent_iff.mpr
  rw [getCut, getL _ hl]
  exact ⟨h0, by simp, c.left _ (letter_mem hl)⟩

/-- An optional integer sum, preserving failure of any individual query. -/
def total (f : Nat → Option Int) : List Nat → Option Int
  | [] => some 0
  | j :: js => do
    let x ← f j
    let y ← total f js
    return x+y

def plus (p q : Option Int) : Option Int := do
  let a ← p
  let b ← q
  return a+b

theorem plus_assoc (p q r : Option Int) :
    plus (plus p q) r = plus p (plus q r) := by
  cases p <;> cases q <;> cases r <;> simp [plus, Int.add_assoc]

theorem total_append (f : Nat → Option Int) (js ks : List Nat) :
    total f (js ++ ks) = plus (total f js) (total f ks) := by
  induction js with
  | nil => simp [total, plus]
  | cons j js ih =>
    change plus (f j) (total f (js ++ ks)) = plus (plus (f j) (total f js)) (total f ks)
    rw [ih, plus_assoc]

theorem total_shift (f g : Nat → Option Int) (js : List Nat) (d : Nat)
    (he : ∀ j ∈ js, f (d+j) = g j) :
    total f (js.map (fun x ↦ d+x)) = total g js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons, total, total, he j (.head _), ih (fun k hk ↦ he k (.tail _ hk))]

theorem fold_eq (f : Nat → Option Int) (js : List Nat) (a : Int) :
    js.foldlM (fun s j ↦ do return s + (← f j)) a = plus (some a) (total f js) := by
  induction js generalizing a with
  | nil => simp [total, plus]
  | cons j js ih =>
    rw [List.foldlM_cons]
    cases e : f j with
    | none => simp [e, total, plus]
    | some b =>
      rw [total, e]
      change js.foldlM _ (a+b) = plus (some a) (plus (some b) (total f js))
      rw [ih, ← plus_assoc]
      rfl

theorem extra_eq (w : List Nat) (i : Nat) :
    extra w i = total (contribution w i) (List.range' (i+1) (w.length-(i+1))) := by
  rw [extra, fold_eq]
  simp [plus]

/-- Sum of the signed weights of the corrected right word. -/
def weightSum (v : List Nat) (t : Nat) : Option Int := total (weight v t) (List.range v.length)

theorem total_cross (c : Cut u v m) (hi : i ≤ u.length) {t : Nat}
    (ht : mark (u ++ m :: v) i (m+1) = some t) :
    total (contribution (u ++ m :: v) i) (List.range' (u.length+1) v.length) =
      weightSum v t := by
  rw [List.range'_eq_map_range]
  exact total_shift _ _ _ _ fun j hj ↦ contribution_cross c hi (List.mem_range.mp hj) ht

theorem extra_right (c : Cut u v m) (hi : i ∈ descents v) :
    extra (u ++ m :: v) (u.length+1+i) = extra v i := by
  rw [extra_eq, extra_eq, List.length_append, List.length_cons,
    show u.length + (v.length+1) - (u.length+1+i+1) = v.length-(i+1) by omega,
    show u.length+1+i+1 = u.length+1+(i+1) by omega, ← List.map_add_range']
  apply total_shift
  intro j hj
  obtain ⟨t, ht, he⟩ := List.mem_range'.mp hj
  rw [Nat.one_mul] at he
  exact contribution_right c hi (by omega) (by omega)

theorem extra_cut (c : Cut u v m) (hu : u ≠ []) {t : Nat} (ht : u.min? = some t) :
    extra (u ++ m :: v) u.length = weightSum v t := by
  rw [extra_eq, List.length_append, List.length_cons,
    show u.length + (v.length+1) - (u.length+1) = v.length by omega]
  exact total_cross c (Nat.le_refl _) ((mark_cross_cut c hu).trans ht)

theorem extra_left (c : Cut u v m) (hi : i ∈ descents u) {t : Nat} (ht : mark u i 0 = some t) :
    extra (u ++ m :: v) i = plus (extra u i) (weightSum v t) := by
  have hil := (descent_iff.mp hi).2.1
  have he : total (contribution (u ++ m :: v) i) (List.range' (i+1) (u.length-(i+1))) =
      extra u i := by
    rw [extra_eq]
    have heq := total_shift (contribution (u ++ m :: v) i) (contribution u i)
      (List.range' (i+1) (u.length-(i+1))) 0 (by
        intro j hj
        obtain ⟨t, htl, he⟩ := List.mem_range'.mp hj
        rw [Nat.one_mul] at he
        rw [Nat.zero_add]
        exact contribution_left c hi (by omega) (by omega))
    simpa using heq
  rw [extra_eq, List.length_append, List.length_cons,
    show u.length + (v.length+1) - (i+1) = u.length-(i+1) + (v.length+1) by omega,
    ← List.range'_append_1, show i+1+(u.length-(i+1)) = u.length by omega,
    List.range'_succ, total_append, he, total, contribution_cut c (Nat.le_of_lt hil),
    total_cross c (Nat.le_of_lt hil) ((mark_cross_left c hi).trans ht)]
  simp

theorem weight_leaf (v : List Nat) (t j : Nat)
    (h : j = 0 ∨ v.getD (j-1) 0 < v.getD j 0) :
    weight v t j = some (if t < v.getD j 0 then 1 else 0) := by
  rw [weight, if_pos h]

theorem weight_internal (v : List Nat) (t j b : Nat) (hd : j ∈ descents v)
    (hb : mark v j 0 = some b) :
    weight v t j = some (if t < update (nonTops v) (v.getD 0 0) b
      then 1 - (width v j : Int) else 0) := by
  obtain ⟨hj, _, hh⟩ := descent_iff.mp hd
  rw [weight, if_neg (by omega), hb]
  rfl

theorem weight_some (nd : v.Nodup) (t : Nat) (hj : j < v.length) :
    ∃ x, weight v t j = some x := by
  by_cases h : j = 0 ∨ v.getD (j-1) 0 < v.getD j 0
  · exact ⟨_, weight_leaf v t j h⟩
  · have hd := descent_or_rise nd (by omega) hj (by omega)
    obtain ⟨b, hb⟩ := mark_some_of_descent nd hd 0
    exact ⟨_, weight_internal _ _ _ _ hd hb⟩

theorem contribution_some (nd : w.Nodup) (hi : i ∈ descents w) (hij : i < j)
    (hj : j < w.length) : ∃ x, contribution w i j = some x := by
  cases he : ((w.drop i).take (j+1-i)).min? with
  | none =>
    have hl : ((w.drop i).take (j+1-i)).length > 0 := by
      rw [List.length_take, List.length_drop]; omega
    rw [List.min?_eq_none_iff.mp he] at hl
    contradiction
  | some z =>
    obtain ⟨t, ht⟩ := mark_some_of_descent nd hi (z+1)
    by_cases hz : z = w.getD j 0
    · exact ⟨0, by simp [contribution, he, -List.getD_eq_getElem?_getD, hz]⟩
    by_cases hr : w.getD (j-1) 0 < w.getD j 0
    · exact ⟨if t < w.getD j 0 then 1 else 0, by
        simp [contribution, he, -List.getD_eq_getElem?_getD, hz, ht, hr]⟩
    · have hd := descent_or_rise nd (by omega) hj hr
      obtain ⟨b, hb⟩ := mark_some_of_descent nd hd z
      exact ⟨if t < b then 1 - (width w j : Int) else 0, by
        simp [contribution, he, -List.getD_eq_getElem?_getD, hz, ht, hr, hb]⟩

theorem total_some (f : Nat → Option Int) (js : List Nat)
    (h : ∀ j ∈ js, ∃ x, f j = some x) : ∃ x, total f js = some x := by
  induction js with
  | nil => exact ⟨0, rfl⟩
  | cons j js ih =>
    obtain ⟨x, hx⟩ := h j (.head _)
    obtain ⟨y, hy⟩ := ih fun k hk ↦ h k (.tail _ hk)
    exact ⟨x+y, by rw [total, hx, hy]; rfl⟩

theorem weightSum_some (nd : v.Nodup) (t : Nat) : ∃ x, weightSum v t = some x :=
  total_some _ _ fun _ hj ↦ weight_some nd t (List.mem_range.mp hj)

theorem extra_some (nd : w.Nodup) (hi : i ∈ descents w) : ∃ x, extra w i = some x := by
  rw [extra_eq]
  apply total_some
  intro j hj
  obtain ⟨t, ht, he⟩ := List.mem_range'.mp hj
  rw [Nat.one_mul] at he
  exact contribution_some nd hi (by omega) (by omega)

-- With 2 as the cut, the last descent of 564 gets label 4 and weight -1.
example : weight [5,6,4] 3 2 = some (-1) ∧ weightSum [5,6,4] 3 = some 1 := by decide
example : contribution [3,2,5,6,4] 1 4 = some (-1) ∧
    extra [3,2,5,6,4] 1 = some 1 := by decide
example : contribution [1,3,2,5,6,4] 2 5 = contribution [3,2,5,6,4] 1 4 ∧
    extra [1,3,2,5,6,4] 2 = extra [3,2,5,6,4] 1 := by decide
example : contribution [2,6,3,5,1,4] 2 4 = some 0 ∧
    extra [2,6,3,5,1,4] 2 = plus (extra [2,6,3,5] 2) (weightSum [4] 3) ∧
    extra [2,6,3,5,1,4] 4 = weightSum [4] 2 := by decide
example : extra [2,6,3,5,1] 4 = some 0 ∧ weightSum [] 2 = some 0 := by decide
example : extra [1,4,2,3] 2 = some 0 := by decide
end P32.Contrib
