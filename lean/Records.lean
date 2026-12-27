import Split

/-!
Strict right-to-left records, and the word operation E of inserting a new
minimum immediately before the old one. This module treats the word side
only. Tree identities require a separate comparison with the bijection.
-/

namespace P32

/-- Count positions whose letter is strictly smaller than every later letter. -/
def k : List Nat → Nat
  | [] => 0
  | a :: w => if ∀ x ∈ w, a < x then 1 + k w else k w

theorem k_split (u v : List Nat) (m : Nat) (h : ∀ x ∈ u ++ v, m < x) :
    k (u ++ [m] ++ v) = 1 + k v := by
  induction u with
  | nil =>
    have hv : ∀ x ∈ v, m < x := by simpa using h
    change k (m :: v) = _
    rw [k, if_pos hv]
  | cons a u ih =>
    have ham : ¬ ∀ x ∈ u ++ [m] ++ v, a < x := by
      intro ha
      exact Nat.lt_asymm (h a (by simp)) (ha m (by simp))
    change k (a :: (u ++ [m] ++ v)) = _
    rw [k, if_neg ham]
    exact ih fun x hx ↦ h x (by simp only [List.cons_append, List.mem_cons]; exact .inr hx)

theorem k_succ (w : List Nat) : k (w.map Nat.succ) = k w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have eq : (∀ x ∈ w.map Nat.succ, a.succ < x) ↔ ∀ x ∈ w, a < x := by simp
    simp only [List.map_cons, k, ih, eq]

theorem bad_succ_iff (w : List Nat) : Bad (w.map Nat.succ) ↔ Bad w := by
  constructor
  · rintro ⟨l, b, c, r, x, y, z, t, he, hzx, hxy, hyt⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append] at he
    obtain ⟨l', a, rfl, _, ha⟩ := List.map_eq_append_iff.mp he
    obtain ⟨x', a', rfl, rfl, ha'⟩ := List.map_eq_cons_iff.mp ha
    obtain ⟨y', d, rfl, rfl, hd⟩ := List.map_eq_cons_iff.mp ha'
    obtain ⟨b', e, rfl, _, he'⟩ := List.map_eq_append_iff.mp hd
    obtain ⟨z', f, rfl, rfl, hf⟩ := List.map_eq_cons_iff.mp he'
    obtain ⟨c', g, rfl, _, hg⟩ := List.map_eq_append_iff.mp hf
    obtain ⟨t', r', rfl, rfl, _⟩ := List.map_eq_cons_iff.mp hg
    exact ⟨l', b', c', r', x', y', z', t', by simp, Nat.lt_of_succ_lt_succ hzx,
      Nat.lt_of_succ_lt_succ hxy, Nat.lt_of_succ_lt_succ hyt⟩
  · rintro ⟨l, b, c, r, x, y, z, t, rfl, hzx, hxy, hyt⟩
    exact ⟨l.map Nat.succ, b.map Nat.succ, c.map Nat.succ, r.map Nat.succ,
      x.succ, y.succ, z.succ, t.succ, by simp, Nat.succ_lt_succ hzx,
      Nat.succ_lt_succ hxy, Nat.succ_lt_succ hyt⟩

/-- Insert 0 before the first 1 and increment every letter. -/
def insertE : List Nat → List Nat
  | [] => [1]
  | a :: w => if a = 1 then 1 :: 2 :: w.map Nat.succ else a.succ :: insertE w

/-- The inverse on E-outputs. Its domain test is separate from the operation. -/
def deleteE (w : List Nat) : List Nat := (w.erase 1).map Nat.pred

theorem insertE_split (u v : List Nat) (h : 1 ∉ u) :
    insertE (u ++ [1] ++ v) = u.map Nat.succ ++ [1] ++ 2 :: v.map Nat.succ := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have ha : a ≠ 1 := fun he ↦ h (by simp [he])
    simp only [List.cons_append, insertE, if_neg ha, List.map_cons]
    rw [ih (fun hm ↦ h (.tail _ hm))]

theorem deleteE_insertE (w : List Nat) (h : ∀ x ∈ w, 0 < x) :
    deleteE (insertE w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases ha : a = 1
    · subst a
      simp [insertE, deleteE, Function.comp_def]
    · have h1 : a.succ ≠ 1 := Nat.ne_of_gt (Nat.succ_lt_succ (h a (by simp)))
      have hw := ih (fun x hx ↦ h x (.tail _ hx))
      have hb : ¬(a.succ == 1) = true := by simpa using h1
      simp only [insertE, if_neg ha, deleteE, List.erase_cons_tail hb, List.map_cons,
        Nat.pred_succ] at hw ⊢
      rw [hw]

theorem empty_bad : ¬ Bad [] := by
  rintro ⟨l, b, c, r, x, y, z, t, he, _⟩
  simp at he

theorem min_front (v : List Nat) (m : Nat) (h : ∀ x ∈ v, m < x) :
    Bad (m :: v) ↔ Bad v := by
  have he : ∀ y, ¬ Top [] y := fun _ hy ↦ List.not_mem_nil hy.mem
  simpa [empty_bad, he] using bad_split_iff [] v m (by simpa using h)

theorem add_one_before_two (u v : List Nat) (h : ∀ x ∈ u ++ v, 2 < x) :
    Bad (u ++ [1] ++ 2 :: v) ↔ Bad (u ++ [2] ++ v) := by
  have h1 : ∀ x ∈ u ++ 2 :: v, 1 < x := by
    intro x hx
    rcases List.mem_append.mp hx with hu | hv
    · exact Nat.lt_trans (by decide : 1 < 2) (h x (List.mem_append_left _ hu))
    rcases List.mem_cons.mp hv with rfl | ht
    · decide
    · exact Nat.lt_trans (by decide : 1 < 2) (h x (List.mem_append_right _ ht))
  have hv : ∀ x ∈ v, 2 < x := fun x hx ↦ h x (List.mem_append_right _ hx)
  rw [bad_split_iff u _ 1 h1, bad_split_iff u _ 2 h, min_front v 2 hv]
  refine or_congr_right <| or_congr_right <| ⟨?_, ?_⟩
  · rintro ⟨y, hy, t, ht, hyt⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact False.elim (Nat.lt_asymm (h y (List.mem_append_left _ hy.mem)) hyt)
    · exact ⟨y, hy, t, ht, hyt⟩
  · rintro ⟨y, hy, t, ht, hyt⟩
    exact ⟨y, hy, t, .tail _ ht, hyt⟩

theorem lifted_gt_two {u v : List Nat} (h : ∀ x ∈ u ++ v, 1 < x) :
    ∀ x ∈ u.map Nat.succ ++ v.map Nat.succ, 2 < x := by
  rw [← List.map_append]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact Nat.succ_lt_succ (h y hy)

/-- E preserves and reflects the original forbidden pattern. -/
theorem bad_insertE_iff (u v : List Nat) (h : ∀ x ∈ u ++ v, 1 < x) :
    Bad (insertE (u ++ [1] ++ v)) ↔ Bad (u ++ [1] ++ v) := by
  have hu : 1 ∉ u := fun hx ↦ Nat.lt_irrefl _ (h 1 (List.mem_append_left _ hx))
  rw [insertE_split u v hu, add_one_before_two _ _ (lifted_gt_two h)]
  rw [← bad_succ_iff (u ++ [1] ++ v)]
  simp

/-- E adds exactly one right-to-left record. -/
theorem k_insertE (u v : List Nat) (h : ∀ x ∈ u ++ v, 1 < x) :
    k (insertE (u ++ [1] ++ v)) = 1 + k (u ++ [1] ++ v) := by
  have hu : 1 ∉ u := fun hx ↦ Nat.lt_irrefl _ (h 1 (List.mem_append_left _ hx))
  have hv : ∀ x ∈ v.map Nat.succ, 2 < x :=
    fun x hx ↦ lifted_gt_two h x (List.mem_append_right _ hx)
  have h1 : ∀ x ∈ u.map Nat.succ ++ 2 :: v.map Nat.succ, 1 < x := by
    intro x hx
    rcases List.mem_append.mp hx with ha | hb
    · exact Nat.lt_trans (by decide : 1 < 2) (lifted_gt_two h x (List.mem_append_left _ ha))
    rcases List.mem_cons.mp hb with rfl | ht
    · decide
    · exact Nat.lt_trans (by decide : 1 < 2) (hv _ ht)
  rw [insertE_split u v hu, k_split _ _ 1 h1, k_split u v 1 h, k, if_pos hv, k_succ]

theorem top_two_insertE (u v : List Nat) (h : 1 ∉ u) :
    Top (insertE (u ++ [1] ++ v)) 2 := by
  rw [insertE_split u v h]
  exact ⟨u.map Nat.succ, v.map Nat.succ, 1, by simp, by decide⟩

/-- On a positive word the predecessor in an ascent to 2 can only be 1. -/
theorem top_two_iff (w : List Nat) (h : ∀ x ∈ w, 0 < x) :
    Top w 2 ↔ ∃ u v : List Nat, w = u ++ [1] ++ 2 :: v := by
  constructor
  · rintro ⟨u, v, x, rfl, hx⟩
    have h0 := h x (by simp)
    have he : x = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hx) h0
    exact ⟨u, v, by simp [he]⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨u, v, 1, by simp, by decide⟩

theorem recover_succ (u : List Nat) (h : ∀ x ∈ u, 0 < x) :
    (u.map Nat.pred).map Nat.succ = u := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id)
    fun x hx ↦ Nat.succ_pred_eq_of_pos (h x hx)).trans (List.map_id _)

/-- Reverse round trip for positive distinct words satisfying the branch test. -/
theorem insertE_deleteE (w : List Nat) (h : ∀ x ∈ w, 0 < x) (nd : w.Nodup)
    (ht : w = [1] ∨ Top w 2) : insertE (deleteE w) = w := by
  rcases ht with rfl | ht
  · rfl
  obtain ⟨u, v, rfl⟩ := (top_two_iff w h).mp ht
  have hu : ∀ x ∈ u, 0 < x := fun x hx ↦ h x (by simp [hx])
  have hv : ∀ x ∈ v, 0 < x := fun x hx ↦ h x (by simp [hx])
  have h1 : 1 ∉ u := fun hx ↦
    (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2 1 hx 1 (by simp) rfl
  have h2 : 2 ∉ u := fun hx ↦
    (List.nodup_append.mp nd).2.2 2 (by simp [hx]) 2 (by simp) rfl
  have h3 : 1 ∉ u.map Nat.pred := by
    intro hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    have he' := Nat.succ_pred_eq_of_pos (hu a ha)
    rw [he] at he'
    exact h2 (by change Nat.succ 1 ∈ u; rw [he']; exact ha)
  have hd : deleteE (u ++ [1] ++ 2 :: v) = u.map Nat.pred ++ [1] ++ v.map Nat.pred := by
    simp only [deleteE, List.append_assoc, List.cons_append, List.nil_append,
      List.erase_append_right _ h1, List.erase_cons_head, List.map_append, List.map_cons]
    rfl
  rw [hd, insertE_split _ _ h3, recover_succ u hu, recover_succ v hv]

/-- The alphabet update holds even before restricting to permutations. -/
theorem insertE_perm (w : List Nat) :
    (insertE w).Perm (1 :: w.map Nat.succ) := by
  induction w with
  | nil => exact .refl _
  | cons a w ih =>
    by_cases ha : a = 1
    · subst a
      exact .refl _
    · rw [insertE, if_neg ha, List.map_cons]
      exact (ih.cons _).trans (.swap _ _ _)

theorem range_succ (n : Nat) :
    List.range' 1 (n + 1) = 1 :: (List.range' 1 n).map Nat.succ := by
  have h : Nat.succ = fun x ↦ 1 + x := funext fun x ↦ Nat.add_comm x 1
  rw [List.range'_succ, h, List.map_add_range']

theorem positive_perm {w : List Nat} {n : Nat} (hw : w.Perm (List.range' 1 n)) :
    ∀ x ∈ w, 0 < x := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_range'.mp (hw.mem_iff.mp hx)
  exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right _ _)

theorem perm_cut {w : List Nat} {n : Nat} (hw : w.Perm (List.range' 1 (n + 1))) :
    ∃ u v : List Nat, w = u ++ [1] ++ v ∧ ∀ x ∈ u ++ v, 1 < x := by
  have h1 : 1 ∈ w := hw.mem_iff.mpr (by rw [range_succ]; simp)
  obtain ⟨u, v, rfl⟩ := List.append_of_mem h1
  refine ⟨u, v, by simp, ?_⟩
  have hp : (u ++ v).Perm ((List.range' 1 n).map Nat.succ) := by
    rw [range_succ] at hw
    exact (List.perm_middle.symm.trans hw).cons_inv
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hx)
  exact Nat.succ_lt_succ (positive_perm (.refl _) a ha)

/-- Forward E on permutations, with its alphabet, avoidance, record count,
branch test and inverse. The empty parent is included. -/
theorem insertE_spec (w : List Nat) (n : Nat) (hw : w.Perm (List.range' 1 n)) :
    (insertE w).Perm (List.range' 1 (n+1)) ∧
    (¬ Bad (insertE w) ↔ ¬ Bad w) ∧
    k (insertE w) = 1 + k w ∧
    (insertE w = [1] ∨ Top (insertE w) 2) ∧
    deleteE (insertE w) = w := by
  refine ⟨?_, ?_⟩
  · rw [range_succ]
    exact (insertE_perm w).trans ((hw.map Nat.succ).cons _)
  have hr := deleteE_insertE w (positive_perm hw)
  cases n with
  | zero =>
    obtain rfl := hw.eq_nil
    have hs : ¬ Bad [1] := fun hb ↦ empty_bad ((min_front [] 1 (by simp)).mp hb)
    exact ⟨iff_of_true hs empty_bad, by decide, .inl rfl, hr⟩
  | succ n =>
    obtain ⟨u, v, rfl, h⟩ := perm_cut hw
    have hu : 1 ∉ u := fun hx ↦ Nat.lt_irrefl _ (h 1 (List.mem_append_left _ hx))
    exact ⟨not_congr (bad_insertE_iff u v h), k_insertE u v h,
      .inr (top_two_insertE u v hu), hr⟩

/-- Inverse E on its exact branch, including the singleton child. -/
theorem deleteE_spec (w : List Nat) (n : Nat) (hw : w.Perm (List.range' 1 (n+1)))
    (ht : w = [1] ∨ Top w 2) :
    (deleteE w).Perm (List.range' 1 n) ∧
    (¬ Bad (deleteE w) ↔ ¬ Bad w) ∧
    k w = 1 + k (deleteE w) ∧ insertE (deleteE w) = w := by
  have nd : w.Nodup := hw.symm.nodup (List.nodup_range' _)
  have hr := insertE_deleteE w (positive_perm hw) nd ht
  have hp : (deleteE w).Perm (List.range' 1 n) := by
    rw [range_succ] at hw
    have hs := (insertE_perm (deleteE w)).symm
    rw [hr] at hs
    have hm := (hs.trans hw).cons_inv.map Nat.pred
    simpa [Function.comp_def] using hm
  obtain ⟨_, hb, hk, _⟩ := insertE_spec _ _ hp
  rw [hr] at hb hk
  exact ⟨hp, hb.symm, hk, hr⟩

/-- Precisely the singleton and the words with ascent top 2 are E-outputs.
Every such child has exactly one E-parent in the smaller symmetric group. -/
theorem e_parent_iff (w : List Nat) (n : Nat) (hw : w.Perm (List.range' 1 (n+1))) :
    (w = [1] ∨ Top w 2) ↔
      ∃ p : List Nat, p.Perm (List.range' 1 n) ∧ insertE p = w ∧
        ∀ q, q.Perm (List.range' 1 n) → insertE q = w → q = p := by
  constructor
  · intro ht
    obtain ⟨hp, _, _, hr⟩ := deleteE_spec w n hw ht
    refine ⟨deleteE w, hp, hr, ?_⟩
    intro q hq he
    rw [← he, deleteE_insertE q (positive_perm hq)]
  · rintro ⟨p, hp, rfl, _⟩
    exact (insertE_spec p n hp).2.2.2.1


end P32
