import Std

/-!
For lists of natural labels, cut at a strict minimum. The pattern is witnessed
by four positions with the first two adjacent. No density or positivity of
the alphabet is needed. Equation (3) uses distinct letters only for strictness.
-/

namespace P32

def Bad (w : List Nat) : Prop :=
  ∃ (l b c r : List Nat) (x y z t : Nat),
    w = l ++ [x,y] ++ b ++ [z] ++ c ++ [t] ++ r ∧ z < x ∧ x < y ∧ y < t

def Top (w : List Nat) (y : Nat) : Prop :=
  ∃ (l r : List Nat) (x : Nat), w = l ++ [x,y] ++ r ∧ x < y

theorem Top.mem {w : List Nat} {y : Nat} (hy : Top w y) : y ∈ w := by
  obtain ⟨l, r, x, rfl, _⟩ := hy
  simp

/-- Locate the selected occurrence of x relative to the cut. -/
theorem locate {u v l r : List Nat} {m x : Nat}
    (he : u ++ m :: v = l ++ x :: r) :
    (∃ s, u = l ++ x :: s ∧ r = s ++ m :: v) ∨
    (x = m ∧ v = r) ∨ (∃ p, v = p ++ x :: r) := by
  rcases List.append_eq_append_iff.mp he with ⟨p, _, hp⟩ | ⟨s, hu, hs⟩
  · cases p with
    | nil =>
      obtain ⟨h, h'⟩ := List.cons.inj hp
      exact .inr (.inl ⟨h.symm, h'⟩)
    | cons a p => exact .inr (.inr ⟨p, (List.cons.inj hp).2⟩)
  · cases s with
    | nil => exact .inr (.inl ⟨(List.cons.inj hs).1, (List.cons.inj hs).2.symm⟩)
    | cons a s =>
      obtain ⟨rfl, h'⟩ := List.cons.inj hs
      exact .inl ⟨s, hu, h'⟩

/-- An ascent cannot end on the minimum. -/
theorem locateRise {u v l r : List Nat} {m x y : Nat}
    (h : ∀ a ∈ u ++ v, m < a)
    (he : u ++ m :: v = l ++ x :: y :: r) (hxy : x < y) :
    (∃ s, u = l ++ x :: y :: s ∧ r = s ++ m :: v) ∨
    (x = m ∧ v = y :: r) ∨ (∃ p, v = p ++ x :: y :: r) := by
  rcases locate he with ⟨s, hu, hs⟩ | hmv
  · cases s with
    | nil =>
      have hmx := h x (by rw [hu]; simp)
      have hym := (List.cons.inj hs).1
      exact False.elim <| Nat.lt_irrefl m (Nat.lt_trans hmx (hym ▸ hxy : x < m))
    | cons a s =>
      obtain ⟨rfl, h'⟩ := List.cons.inj hs
      exact .inl ⟨s, hu, h'⟩
  · exact .inr hmv

/-- The only new ascent top at the cut is the first letter of the right word. -/
theorem top_split_iff (u v : List Nat) (m y : Nat) (h : ∀ x ∈ u ++ v, m < x) :
    Top (u ++ [m] ++ v) y ↔ Top u y ∨ Top v y ∨ v.head? = some y := by
  constructor
  · rintro ⟨l, r, x, he, hxy⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append] at he
    rcases locateRise h he hxy with ⟨s, hu, _⟩ | ⟨_, hv⟩ | ⟨p, hv⟩
    · exact .inl ⟨l, s, x, by simp [hu], hxy⟩
    · exact .inr (.inr (by simp [hv]))
    · exact .inr (.inl ⟨p, r, x, by simp [hv], hxy⟩)
  · rintro (⟨l, r, x, rfl, hxy⟩ | ⟨l, r, x, rfl, hxy⟩ | hv)
    · exact ⟨l, r ++ m :: v, x, by simp, hxy⟩
    · exact ⟨u ++ [m] ++ l, r, x, by simp, hxy⟩
    · cases v with
      | nil => simp at hv
      | cons a r =>
        obtain rfl : a = y := by simpa using hv
        exact ⟨u, r, m, by simp, h a (by simp)⟩

/-- A forbidden occurrence is local, or there is a left ascent topped below a
right letter. The converse uses the cut letter itself as the third position. -/
theorem bad_split_iff (u v : List Nat) (m : Nat) (h : ∀ x ∈ u ++ v, m < x) :
    Bad (u ++ [m] ++ v) ↔
      Bad u ∨ Bad v ∨ ∃ y, Top u y ∧ ∃ t ∈ v, y < t := by
  constructor
  · rintro ⟨l, b, c, r, x, y, z, t, he, hzx, hxy, hyt⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append] at he
    rcases locateRise h he hxy with ⟨s, hu, hs⟩ | ⟨hxm, hv⟩ | ⟨p, hv⟩
    · have ht : s ++ m :: v = (b ++ z :: c) ++ t :: r := by simp [← hs]
      rcases locate ht with ⟨q, hq, _⟩ | ⟨htm, _⟩ | ⟨p, hp⟩
      · exact .inl ⟨l, b, c, q, x, y, z, t, by simp [hu, hq], hzx, hxy, hyt⟩
      · have hmx := h x (by rw [hu]; simp)
        exact False.elim <| Nat.lt_irrefl m (Nat.lt_trans hmx (Nat.lt_trans hxy (htm ▸ hyt : y < m)))
      · exact .inr (.inr ⟨y, ⟨l, s, x, by simp [hu], hxy⟩, t, by simp [hp], hyt⟩)
    · have hmz := h z (by rw [hv]; simp)
      exact False.elim <| Nat.lt_irrefl m (Nat.lt_trans hmz (hxm ▸ hzx : z < m))
    · exact .inr (.inl ⟨p, b, c, r, x, y, z, t, by simp [hv], hzx, hxy, hyt⟩)
  · rintro (⟨l, b, c, r, x, y, z, t, rfl, hzx, hxy, hyt⟩ |
        ⟨l, b, c, r, x, y, z, t, rfl, hzx, hxy, hyt⟩ |
        ⟨y, ⟨l, b, x, hu, hxy⟩, t, ht, hyt⟩)
    · exact ⟨l, b, c, r ++ m :: v, x, y, z, t, by simp, hzx, hxy, hyt⟩
    · exact ⟨u ++ [m] ++ l, b, c, r, x, y, z, t, by simp, hzx, hxy, hyt⟩
    · obtain ⟨c, r, hv⟩ := List.append_of_mem ht
      exact ⟨l, b, c, r, x, y, m, t, by simp [hu, hv], h x (by simp [hu]), hxy, hyt⟩

/-- Avoidance on arbitrary lists with a strict minimum, allowing repeated letters. -/
theorem split_iff (u v : List Nat) (m : Nat) (h : ∀ x ∈ u ++ v, m < x) :
    ¬ Bad (u ++ [m] ++ v) ↔ ¬ Bad u ∧ ¬ Bad v ∧ ∀ y, Top u y → ∀ t ∈ v, t ≤ y := by
  rw [bad_split_iff u v m h]
  simp [not_or]

/-- Equation (3) for distinct letters, including either empty side. -/
theorem split_iff_strict (u v : List Nat) (m : Nat) (h : ∀ x ∈ u ++ v, m < x)
    (nd : (u ++ [m] ++ v).Nodup) :
    ¬ Bad (u ++ [m] ++ v) ↔ ¬ Bad u ∧ ¬ Bad v ∧ ∀ y, Top u y → ∀ t ∈ v, t < y := by
  rw [split_iff u v m h]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hle y hy t ht
    have hne := (List.nodup_append.mp nd).2.2 y (List.mem_append_left _ hy.mem) t ht
    exact Nat.lt_of_le_of_ne (hle y hy t ht) (Ne.symm hne)
  · exact fun hlt y hy t ht ↦ Nat.le_of_lt (hlt y hy t ht)


end P32
