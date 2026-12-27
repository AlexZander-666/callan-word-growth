import Edge

/-! Exact multiplicities for the actual outputs of the word algorithm. -/

namespace P32.Word

/-- No key is repeated, including the separate E at the start. -/
theorem keys_nodup (w : List Nat) : (keys w).Nodup := by
  rw [keys, List.nodup_cons]
  constructor
  · simp
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro j _
      apply List.pairwise_map.mpr
      exact (List.nodup_range' 1).imp fun h he ↦ h (Key.segment.inj he).1
    · apply (List.nodup_range' 1).imp
      intro i j h x hx y hy he
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact h (Key.segment.inj he).2

end P32.Word

namespace P32.Result
open Word

variable {w v : List Nat} {e e' : Word.Key} {n i : Nat}

/-- Enumerate the actual children in the order given by keys. -/
def children (w : List Nat) : List (List Nat) := (keys w).filterMap (forward w)

/-- The number of right-to-left minima prescribed by a key. -/
def childCount (n : Nat) : Word.Key → Nat
  | .E => n+1
  | .segment _ j => n-j+1

theorem forward_count (hf : forward w e = some v) : k v = childCount (k w) e := by
  have ha := forward_sound hf
  obtain ⟨⟨pw,_⟩,_,hle,_⟩ := accepted_valid ha
  have le := (mem_keys _ _).mp hle
  cases e with
  | E =>
    have hk := (insertE_spec w _ pw).2.2.1
    simp only [accepts, Bool.and_eq_true, beq_iff_eq] at ha
    rw [← ha.2.1, hk, childCount, Nat.add_comm]
  | segment a j =>
    simp only [accepts, Bool.and_eq_true, beq_iff_eq] at ha
    have hk := ha.2.1.2
    rw [legal, decide_eq_true_eq] at le
    rw [childCount]
    omega

theorem forward_count_max_iff (hf : forward w e = some v) :
    k v = k w + 1 ↔ e = .E := by
  have hl := (mem_keys _ _).mp (accepted_valid (forward_sound hf)).2.2.1
  rw [forward_count hf]
  cases e with
  | E => simp [childCount]
  | segment a j =>
    rw [legal, decide_eq_true_eq] at hl
    simp [childCount]
    omega

theorem key_has_child (hw : admissible w = true) (he : e ∈ keys w) :
    ∃ v, forward w e = some v := by
  obtain ⟨pw,ok⟩ := (admissible_iff _).mp hw
  obtain ⟨v,_,_,hv,_⟩ := direct_growth pw ok ((mem_keys _ _).mp he)
  exact ⟨v,hv⟩

theorem forward_inj (hw : admissible w = true) (he : e ∈ keys w)
    (eq : forward w e = forward w e') : e = e' := by
  obtain ⟨v,hv⟩ := key_has_child hw he
  exact accepted_key_unique (forward_sound hv) (forward_sound (eq.symm.trans hv))

theorem all_outputs_nodup (hw : admissible w = true) :
    ((keys w).map (forward w)).Nodup := by
  apply List.pairwise_map.mpr
  apply (keys_nodup w).imp_of_mem
  exact fun he _ h eq ↦ h (forward_inj hw he eq)

theorem children_nodup (w : List Nat) : (children w).Nodup := by
  apply List.pairwise_filterMap.mpr
  apply (keys_nodup w).imp
  intro e e' h v hv u hu eq
  subst u
  exact h (accepted_key_unique (forward_sound hv) (forward_sound hu))

theorem counts_eq (hw : admissible w = true) :
    (children w).map k = (keys w).map (childCount (k w)) := by
  unfold children
  suffices ∀ es : List Word.Key, (∀ e ∈ es, e ∈ keys w) →
      (es.filterMap (forward w)).map k = es.map (childCount (k w)) from
    this _ (fun _ h ↦ h)
  intro es sub
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨v,hv⟩ := key_has_child hw (sub _ (.head _))
    simp [hv, forward_count hv, ih (fun x hx ↦ sub _ (.tail _ hx))]

theorem children_length (hw : admissible w = true) : (children w).length = (keys w).length := by
  simpa using congrArg List.length (counts_eq hw)

/-- The E output comes first. Each consecutive block with a common j consists
of exactly n-j+1 copies of n-j+1 in the record-count list. -/
theorem count_blocks (hw : admissible w = true) :
    (children w).map k = (k w + 1) ::
      (List.range' 1 (k w)).flatMap (fun j ↦ List.replicate (k w - j + 1) (k w - j + 1)) := by
  rw [counts_eq hw, keys, List.map_cons, List.map_flatMap]
  simp [List.map_map, Function.comp_def, childCount, List.map_const']

theorem block_count (ns : List Nat) (h : ∀ j ∈ ns, 1 ≤ j ∧ j ≤ n) (i : Nat) :
    (ns.flatMap (fun j ↦ List.replicate (n-j+1) (n-j+1))).count i =
      i * ns.count (n+1-i) := by
  induction ns with
  | nil => simp
  | cons j ns ih =>
    have hj := h j (.head _)
    rw [List.flatMap_cons, List.count_append, List.count_replicate, List.count_cons,
      ih (fun x hx ↦ h x (.tail _ hx)), Nat.mul_add]
    simp only [beq_iff_eq]
    by_cases he : n-j+1 = i
    · have he' : j = n+1-i := by omega
      rw [if_pos he, if_pos he', Nat.mul_one]
      omega
    · have he' : j ≠ n+1-i := by omega
      simp only [if_neg he, if_neg he', Nat.mul_zero, Nat.add_zero, Nat.zero_add]

/-- A closed formula for every label, including zero and all out-of-range labels. -/
theorem child_multiplicity (hw : admissible w = true) (i : Nat) :
    ((children w).map k).count i =
      if i = k w + 1 then 1 else if 1 ≤ i ∧ i ≤ k w then i else 0 := by
  have hr : ∀ j ∈ List.range' 1 (k w), 1 ≤ j ∧ j ≤ k w := by
    intro j hj
    obtain ⟨x,hx,he⟩ := List.mem_range'.mp hj
    rw [Nat.one_mul] at he
    omega
  have hm : k w + 1 - i ∈ List.range' 1 (k w) ↔ 1 ≤ i ∧ i ≤ k w := by
    constructor
    · intro h
      have := hr _ h
      omega
    · rintro ⟨hi,hl⟩
      exact List.mem_range'.mpr ⟨k w-i, by omega, by rw [Nat.one_mul]; omega⟩
  rw [count_blocks hw, List.count_cons, block_count _ hr, (List.nodup_range' 1).count]
  simp only [hm, beq_iff_eq]
  by_cases hi : i = k w + 1
  · subst i; simp [Nat.not_succ_le_self]
  · rw [if_neg (Ne.symm hi), if_neg hi, Nat.add_zero]
    split <;> simp

theorem child_multiplicity_inner (hw : admissible w = true) (hi : 1 ≤ i) (hl : i ≤ k w) :
    ((children w).map k).count i = i := by
  rw [child_multiplicity hw, if_neg (by omega), if_pos ⟨hi,hl⟩]

theorem child_multiplicity_top (hw : admissible w = true) :
    ((children w).map k).count (k w + 1) = 1 := by
  rw [child_multiplicity hw, if_pos rfl]

theorem top_child_iff (hw : admissible w = true) :
    v ∈ children w ∧ k v = k w + 1 ↔ v = insertE w := by
  have hf : forward w .E = some (insertE w) := by simp [forward, hw]
  constructor
  · rintro ⟨hv,hk⟩
    obtain ⟨e,_,he⟩ := List.mem_filterMap.mp hv
    obtain rfl := (forward_count_max_iff he).mp hk
    exact Option.some.inj (he.symm.trans hf)
  · rintro rfl
    exact ⟨List.mem_filterMap.mpr ⟨.E, by simp [keys], hf⟩, (forward_count_max_iff hf).mpr rfl⟩

theorem empty_distribution : keys [] = [.E] ∧ children [] = [[1]] ∧
    (children []).map k = [1] ∧ inverse [] = none := by decide

/-- All legal keys return distinct actual outputs, with the stated multiplicities.
For the parent hypothesis use precisely a permutation of [1,n] avoiding Bad. -/
theorem forward_distribution (pw : w.Perm (List.range' 1 n)) (ok : ¬ Bad w) :
    (keys w).Nodup ∧ (∀ e ∈ keys w, ∃ v, forward w e = some v) ∧
    ((keys w).map (forward w)).Nodup ∧
    (children w).length = (keys w).length ∧ (children w).Nodup ∧
    (∀ i, 1 ≤ i → i ≤ k w → ((children w).map k).count i = i) ∧
    ((children w).map k).count (k w + 1) = 1 ∧
    (∀ v, v ∈ children w ∧ k v = k w + 1 ↔ v = insertE w) := by
  have hl : w.length = n := by simpa using pw.length_eq
  have hw := (admissible_iff w).mpr ⟨by rw [hl]; exact pw, ok⟩
  exact ⟨keys_nodup w, fun _ he ↦ key_has_child hw he, all_outputs_nodup hw,
    children_length hw, children_nodup w, fun _ hi hj ↦ child_multiplicity_inner hw hi hj,
    child_multiplicity_top hw, fun _ ↦ top_child_iff hw⟩

#guard (children [1,2,3]).map k == [4,3,3,3,2,2,1]
#guard (children [2,1,3]).map k == [3,2,2,1]
#guard (children [1]).map k == [2,1]
#guard (children []).map k == [1]


end P32.Result
