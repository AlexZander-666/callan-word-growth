import Std

/- Static proof objects only. A forest omits the virtual root.
The labels may include zero and need not be consecutive. -/
namespace P32
inductive Tree where
  | node (label : Nat) (children : List Tree)

abbrev Forest := List Tree

namespace Forest
open Tree

def roots (f : Forest) : List Nat := f.map fun | node x _ => x

/-- Preorder list of all (label, outdegree) pairs. -/
def contents : Forest → List (Nat × Nat)
  | [] => []
  | node x c :: r => (x, c.length) :: (contents c ++ contents r)

/-- All descendants of each node have strictly larger labels. -/
def Increasing : Forest → Prop
  | [] => True
  | node x c :: r => (∀ p ∈ contents c, x < p.1) ∧ Increasing c ∧ Increasing r

/-- Remove roots of label ≤ t, promoting their children in their planar order. -/
def cut (t : Nat) : Forest → Forest
  | [] => []
  | node x c :: r =>
    if t < x then node x c :: cut t r else cut t c ++ cut t r

def balance (s : List (Nat × Nat)) : Int :=
  (s.map fun p ↦ (1 : Int) - (p.2 : Int)).sum

def weight (t : Nat) (f : Forest) : Int :=
  balance ((contents f).filter fun p ↦ decide (t < p.1))

theorem contents_append (f g : Forest) :
    contents (f ++ g) = contents f ++ contents g := by
  induction f with
  | nil => simp [contents]
  | cons u r ih => cases u; simp [contents, ih, List.append_assoc]

theorem cut_append (t : Nat) (f g : Forest) :
    cut t (f ++ g) = cut t f ++ cut t g := by
  induction f with
  | nil => simp [cut]
  | cons u r ih =>
    cases u
    simp only [List.cons_append, cut, ih]
    split <;> simp [List.append_assoc]

theorem cut_length_append (t : Nat) (f g : Forest) :
    (cut t (f ++ g)).length = (cut t f).length + (cut t g).length := by
  rw [cut_append, List.length_append]

theorem contents_cut (t : Nat) (f : Forest) (h : Increasing f) :
    contents (cut t f) = (contents f).filter (fun p ↦ decide (t < p.1)) := by
  induction f using contents.induct with
  | case1 => simp [contents, cut]
  | case2 x c r ihc ihr =>
    rw [Increasing] at h
    obtain ⟨hc, ic, ir⟩ := h
    by_cases hx : t < x
    · have keep : (contents c).filter (fun p ↦ decide (t < p.1)) = contents c :=
        List.filter_eq_self.mpr fun p hp ↦ decide_eq_true (Nat.lt_trans hx (hc p hp))
      simp only [cut, hx, if_true, contents, ihr ir, List.filter_cons,
        List.filter_append, keep, decide_true]
    · simp [cut, hx, contents_append, contents, ihc ic, ihr ir, List.filter_append]

theorem balance_eq_length (f : Forest) : balance (contents f) = (f.length : Int) := by
  induction f using contents.induct with
  | case1 => simp [contents, balance]
  | case2 x c r ihc ihr =>
    unfold balance at *
    simp only [contents, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
      ihc, ihr, List.length_cons]
    omega

/-- Formula (1). The sum uses the original outdegree, including for non-roots. -/
theorem cut_length_eq_weight (t : Nat) (f : Forest) (h : Increasing f) :
    ((cut t f).length : Int) = weight t f := by
  rw [← balance_eq_length, contents_cut t f h]
  rfl

/-- The inclusive threshold is total even when x = 0. -/
def atLabel : Nat → Forest → Forest
  | 0, f => f
  | x + 1, f => cut x f

def left (x : Nat) (f : Forest) : Nat := (roots (atLabel x f)).idxOf x

theorem atLabel_append (x : Nat) (f g : Forest) :
    atLabel x (f ++ g) = atLabel x f ++ atLabel x g := by
  cases x with
  | zero => rfl
  | succ t => exact cut_append t f g

theorem left_append_first {x : Nat} {f : Forest} (g : Forest)
    (h : x ∈ roots (atLabel x f)) : left x (f ++ g) = left x f := by
  have app (p q : Forest) : roots (p ++ q) = roots p ++ roots q := List.map_append
  simp only [left, atLabel_append, app, List.idxOf_append, if_pos h]

theorem left_append_second {x : Nat} {f : Forest} (g : Forest)
    (h : x ∉ roots (atLabel x f)) :
    left x (f ++ g) = left x g + (atLabel x f).length := by
  have app (p q : Forest) : roots (p ++ q) = roots p ++ roots q := List.map_append
  simp only [left, atLabel_append, app, List.idxOf_append, if_neg h]
  simp [roots]

/-- Raising one root leaves every strictly higher cut unchanged. -/
theorem cut_promote {m t : Nat} (a c r : Forest) (h : m ≤ t) :
    cut t (a ++ node m c :: r) = cut t (a ++ c ++ r) := by
  simp [cut_append, cut, Nat.not_lt.mpr h, List.append_assoc]

theorem atLabel_promote {m x : Nat} (a c r : Forest) (h : m < x) :
    atLabel x (a ++ node m c :: r) = atLabel x (a ++ c ++ r) := by
  cases x with
  | zero => omega
  | succ t => exact cut_promote a c r (by omega)

theorem left_promote {m x : Nat} (a c r : Forest) (h : m < x) :
    left x (a ++ node m c :: r) = left x (a ++ c ++ r) := by
  unfold left
  rw [atLabel_promote a c r h]

def labels (f : Forest) : List Nat := (contents f).map Prod.fst

theorem labels_cons (m : Nat) (c r : Forest) :
    labels (node m c :: r) = m :: (labels c ++ labels r) := by
  simp only [labels, contents, List.map_cons, List.map_append]

theorem labels_append (f g : Forest) : labels (f ++ g) = labels f ++ labels g := by
  simp only [labels, contents_append, List.map_append]

theorem roots_append (f g : Forest) : roots (f ++ g) = roots f ++ roots g := List.map_append

theorem roots_cons (m : Nat) (c r : Forest) :
    roots (node m c :: r) = m :: roots r := rfl

theorem atLabel_cons (x m : Nat) (c r : Forest) :
    atLabel x (node m c :: r) =
      if x ≤ m then node m c :: atLabel x r else atLabel x c ++ atLabel x r := by
  cases x with
  | zero => simp [atLabel]
  | succ x => simp only [atLabel, cut, Nat.succ_le_iff]

/-- Membership of the queried root is derived, not a lookup convention. -/
theorem mem_roots_atLabel (x : Nat) (f : Forest) (h : Increasing f) :
    x ∈ roots (atLabel x f) ↔ x ∈ labels f := by
  induction f using contents.induct with
  | case1 => cases x <;> simp [atLabel, cut, roots, labels, contents]
  | case2 m c r ihc ihr =>
    rw [Increasing] at h
    obtain ⟨hc, ic, ir⟩ := h
    rw [atLabel_cons, labels_cons]
    split
    · next hx =>
      have ha : x ∉ labels c := by
        intro hmem
        obtain ⟨p, hp, he⟩ := List.mem_map.mp hmem
        have := hc p hp
        omega
      simp [roots_cons, ihr ir, ha]
    · next hx =>
      have ne : x ≠ m := by omega
      simp [roots_append, ihc ic, ihr ir, ne]

theorem atLabel_of_lower_bound (x : Nat) (f : Forest) (h : ∀ y ∈ labels f, x ≤ y) :
    atLabel x f = f := by
  induction f with
  | nil => cases x <;> simp [atLabel, cut]
  | cons u r ih =>
    cases u with
    | node m c =>
      simp only [labels_cons, List.mem_cons, List.mem_append] at h
      rw [atLabel_cons, if_pos (h m (Or.inl rfl)), ih]
      exact fun y hy ↦ h y (Or.inr (Or.inr hy))

theorem atLabel_eq_cut_of_absent (x : Nat) (f : Forest) (h : x ∉ labels f) :
    atLabel x f = cut x f := by
  induction f using contents.induct with
  | case1 => cases x <;> simp [atLabel, cut]
  | case2 m c r ihc ihr =>
    simp only [labels_cons, List.mem_cons, List.mem_append, not_or] at h
    rw [atLabel_cons, cut, ihc h.2.1, ihr h.2.2]
    simp [Nat.le_iff_lt_or_eq, h.1]

/-- The preceding forest contributes formula (1) at the *strict* threshold
when the queried label belongs to the final part and not to the preceding one. -/
theorem left_append_weight {x : Nat} {f : Forest} (g : Forest)
    (inc : Increasing f) (absent : x ∉ labels f) :
    (left x (f ++ g) : Int) = (left x g : Int) + weight x f := by
  have h : x ∉ roots (atLabel x f) := fun hx ↦ absent ((mem_roots_atLabel x f inc).mp hx)
  rw [left_append_second g h, atLabel_eq_cut_of_absent x f absent, Int.natCast_add,
    cut_length_eq_weight x f inc]

theorem left_append_of_mem {x : Nat} {f : Forest} (g : Forest)
    (inc : Increasing f) (mem : x ∈ labels f) :
    left x (f ++ g) = left x f :=
  left_append_first g ((mem_roots_atLabel x f inc).mpr mem)

/-- The position of the newly inserted least root equals the chosen prefix length. -/
theorem left_insert_min (m : Nat) (a c r : Forest)
    (above : ∀ y ∈ labels a, m < y) :
    left m (a ++ node m c :: r) = a.length := by
  have eq := atLabel_of_lower_bound m a fun y hy ↦ Nat.le_of_lt (above y hy)
  have ne : m ∉ roots a := by
    induction a with
    | nil => simp [roots]
    | cons u t ih =>
      cases u with
      | node z d =>
        simp only [labels_cons, List.mem_cons, List.mem_append] at above
        have hz := above z (Or.inl rfl)
        have ht : ∀ y ∈ labels t, m < y := fun y hy ↦ above y (Or.inr (Or.inr hy))
        rw [roots_cons, List.mem_cons]
        exact not_or.mpr ⟨Nat.ne_of_lt hz, ih ht
          (atLabel_of_lower_bound m t fun y hy ↦ Nat.le_of_lt (ht y hy))⟩
  simp [left, atLabel_append, eq, roots_append, List.idxOf_append, ne, atLabel_cons,
    roots_cons, List.idxOf_cons_self]
  simp [roots]


theorem roots_atLabel_sublist (x : Nat) (f : Forest) :
    (roots (atLabel x f)).Sublist (labels f) := by
  induction f using contents.induct with
  | case1 => cases x <;> simp [atLabel, cut, roots, labels, contents]
  | case2 m c r ihc ihr =>
    rw [atLabel_cons, labels_cons]
    split
    · rw [roots_cons]
      exact (ihr.trans (List.sublist_append_right _ _)).cons_cons m
    · rw [roots_append]
      exact (ihc.append ihr).cons m

theorem root_with_degree {x d : Nat} {f : Forest} (inc : Increasing f)
    (pair : (x, d) ∈ contents f) : ∃ c, node x c ∈ atLabel x f ∧ c.length = d := by
  induction f using contents.induct with
  | case1 => simp [contents] at pair
  | case2 m c r ihc ihr =>
    rw [Increasing] at inc
    obtain ⟨hc, ic, ir⟩ := inc
    simp only [contents, List.mem_cons, List.mem_append, Prod.mk.injEq] at pair
    rw [atLabel_cons]
    rcases pair with ⟨rfl, rfl⟩ | h | h
    · exact ⟨c, by simp, rfl⟩
    · have hmx : m < x := hc (x,d) h
      obtain ⟨s, hs, ds⟩ := ihc ic h
      exact ⟨s, by simp [Nat.not_le.mpr hmx, hs], ds⟩
    · obtain ⟨s, hs, ds⟩ := ihr ir h
      exact ⟨s, by split <;> simp [hs], ds⟩

/-- A static pair gives an actual planar root slot and its actual child forest. -/
theorem coordinate_witness {x d : Nat} {f : Forest} (inc : Increasing f)
    (distinct : (labels f).Nodup) (pair : (x, d) ∈ contents f) :
    ∃ a c r : Forest, atLabel x f = a ++ node x c :: r ∧
      c.length = d ∧ a.length = left x f := by
  obtain ⟨c, mem, deg⟩ := root_with_degree inc pair
  obtain ⟨a, r, eq⟩ := List.mem_iff_append.mp mem
  have nd := (roots_atLabel_sublist x f).nodup distinct
  rw [eq, roots_append, roots_cons, List.nodup_append] at nd
  have absent : x ∉ roots a := fun h ↦ nd.2.2 x h x (by simp) rfl
  refine ⟨a, c, r, eq, deg, ?_⟩
  rw [left, eq, roots_append, roots_cons, List.idxOf_append, if_neg absent]
  simp [roots]

/-- The root at the minimum is promoted without changing higher sections.
The two lengths here match the input and the reduced forest in the block clause of fits. -/
theorem promote_lengths (m : Nat) (a c r : Forest) :
    (a ++ node m c :: r).length = a.length + 1 + r.length ∧
      (a ++ c ++ r).length = a.length + c.length + r.length := by
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/- Not included here: leaf-order legality, realization of Correction.Code, the θ bridge,
the word bijections or the proof that the word position formula computes these pairs. -/
end Forest
end P32
