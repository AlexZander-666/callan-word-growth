import Forest

/- Unbounded separation of ordered, increasing, distinctly labelled forests.
Leaves are read from the preorder list, ignoring precisely the nodes of positive degree.
Their order is therefore the planar leaf order. There is no virtual-root label in this file. -/
namespace P32.Forest
open Tree

def leaves (f : Forest) : List Nat :=
  ((contents f).filter (fun p ↦ p.2 == 0)).map Prod.fst

structure Valid (f : Forest) : Prop where
  inc : Increasing f
  distinct : (labels f).Nodup
  ordered : (leaves f).Pairwise (· < ·)

theorem mem_leaves (x : Nat) (f : Forest) : x ∈ leaves f ↔ (x,0) ∈ contents f := by
  simp only [leaves, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩, ⟨h,hb⟩, ha⟩
    change b = 0 at hb
    change a = x at ha
    subst a b
    exact h
  · exact fun h ↦ ⟨(x,0), ⟨h,rfl⟩, rfl⟩

theorem mem_labels (x : Nat) (f : Forest) : x ∈ labels f ↔ ∃ d, (x,d) ∈ contents f := by
  constructor
  · intro h
    obtain ⟨⟨a,d⟩, ha, eq⟩ := List.mem_map.mp h
    change a = x at eq
    subst a
    exact ⟨d, ha⟩
  · rintro ⟨d,h⟩
    exact List.mem_map.mpr ⟨(x,d), h, rfl⟩

theorem leaves_append (f g : Forest) : leaves (f ++ g) = leaves f ++ leaves g := by
  simp only [leaves, contents_append, List.filter_append, List.map_append]

theorem leaves_cons (m : Nat) (c r : Forest) :
    leaves (node m c :: r) =
      if c = [] then m :: leaves r else leaves c ++ leaves r := by
  cases c <;> simp [leaves, contents, List.filter_append]

theorem exists_leaf (f : Forest) (h : f ≠ []) : ∃ x, x ∈ leaves f := by
  induction f using contents.induct with
  | case1 => exact (h rfl).elim
  | case2 m c r ihc _ =>
    rw [leaves_cons]
    split
    · exact ⟨m, by simp⟩
    · next hc =>
      obtain ⟨x,hx⟩ := ihc hc
      exact ⟨x, List.mem_append_left _ hx⟩

theorem increasing_append (f g : Forest) :
    Increasing (f ++ g) ↔ Increasing f ∧ Increasing g := by
  induction f with
  | nil => simp [Increasing]
  | cons u f ih => cases u; simp only [List.cons_append, Increasing, ih, and_assoc]

theorem valid_promote {a c r : Forest} {m : Nat} (v : Valid (a ++ node m c :: r)) :
    Valid (a ++ c ++ r) := by
  obtain ⟨hi,hd,ho⟩ := v
  rw [increasing_append, Increasing] at hi
  rw [labels_append, labels_cons] at hd
  rw [leaves_append, leaves_cons] at ho
  rw [List.append_assoc]
  constructor
  · rw [increasing_append, increasing_append]
    exact ⟨hi.1, hi.2.2.1, hi.2.2.2⟩
  · rw [labels_append, labels_append]
    exact ((List.Sublist.refl _).append ((List.Sublist.refl _).cons m)).nodup hd
  · rw [leaves_append, leaves_append]
    split at ho
    · next eq =>
      subst c
      simp only [leaves, contents, List.filter_nil, List.map_nil, List.nil_append]
      exact List.Pairwise.sublist ((List.Sublist.refl _).append
        ((List.Sublist.refl _).cons m)) ho
    · exact ho

theorem promoted_absent {a c r : Forest} {m : Nat}
    (nd : (labels (a ++ node m c :: r)).Nodup) :
    m ∉ labels (a ++ c ++ r) := by
  rw [labels_append, labels_cons, List.nodup_append, List.nodup_cons] at nd
  rw [List.append_assoc, labels_append, labels_append, List.mem_append]
  exact not_or.mpr ⟨fun h ↦ nd.2.2 m h m (by simp) rfl, nd.2.1.1⟩

theorem promoted_pair {a c r : Forest} {m : Nat}
    (nd : (labels (a ++ node m c :: r)).Nodup) (x d : Nat) :
    (x,d) ∈ contents (a ++ c ++ r) ↔ x ≠ m ∧ (x,d) ∈ contents (a ++ node m c :: r) := by
  have ne (hx : (x,d) ∈ contents (a ++ c ++ r)) : x ≠ m := by
    rintro rfl
    exact promoted_absent nd ((mem_labels _ _).mpr ⟨d,hx⟩)
  by_cases he : x = m
  · exact iff_of_false (fun h ↦ ne h he) (fun h ↦ h.1 he)
  · simp only [List.append_assoc, contents_append, contents, List.mem_cons,
      List.mem_append, Prod.mk.injEq, he, false_and, false_or, ne_eq, not_false_eq_true, true_and]

/-- A minimum leaf cannot have any forest on its left. -/
theorem least_leaf_first {a r : Forest} {m : Nat}
    (ord : (leaves (a ++ node m [] :: r)).Pairwise (· < ·))
    (least : ∀ x ∈ labels (a ++ node m [] :: r), m ≤ x) : a = [] := by
  apply Classical.byContradiction
  intro ha
  obtain ⟨x, hx⟩ := exists_leaf a ha
  have hx' := (mem_labels x a).mpr ⟨0, (mem_leaves x a).mp hx⟩
  rw [leaves_append, leaves_cons, if_pos rfl, List.pairwise_append] at ord
  have lt := ord.2.2 x hx m (by simp)
  rw [labels_append] at least
  exact Nat.not_lt.mpr (least x (List.mem_append_left _ hx')) lt


theorem least_split {f : Forest} {m d : Nat} (v : Valid f) (pair : (m,d) ∈ contents f)
    (least : ∀ x ∈ labels f, m ≤ x) :
    ∃ a c r : Forest, f = a ++ node m c :: r ∧ c.length = d ∧
      a.length = if d = 0 then 0 else left m f := by
  obtain ⟨a,c,r,eq,degree,pos⟩ := coordinate_witness v.inc v.distinct pair
  rw [atLabel_of_lower_bound m f least] at eq
  refine ⟨a,c,r,eq,degree,?_⟩
  split
  · next hd =>
    have nilc := List.eq_nil_of_length_eq_zero (degree.trans hd)
    subst c f
    rw [least_leaf_first v.ordered least]
    rfl
  · exact pos

theorem labels_empty (f : Forest) (h : labels f = []) : f = [] := by
  cases f with
  | nil => rfl
  | cons u r => cases u; simp [labels_cons] at h

/-- Induction on the number of labels. No density or lower endpoint is imposed. -/
theorem separate_aux (n : Nat) (f g : Forest) (bound : (labels f).length < n)
    (vf : Valid f) (vg : Valid g)
    (deg : ∀ x d, (x,d) ∈ contents f ↔ (x,d) ∈ contents g)
    (pos : ∀ x d, (x,d+1) ∈ contents f → left x f = left x g) : f = g := by
  induction n generalizing f g with
  | zero => omega
  | succ n ih =>
    have same (x : Nat) : x ∈ labels f ↔ x ∈ labels g := by
      simp only [mem_labels, deg]
    by_cases empty : labels f = []
    · have eg : labels g = [] := by
        apply Classical.byContradiction
        intro hg
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hg
        have := (same x).mpr hx
        simp [empty] at this
      exact (labels_empty f empty).trans (labels_empty g eg).symm
    let m := (labels f).min empty
    have lo : ∀ x ∈ labels f, m ≤ x := fun _ hx ↦ List.min_le_of_mem hx
    have lo' : ∀ x ∈ labels g, m ≤ x := fun x hx ↦ lo x ((same x).mpr hx)
    obtain ⟨d,p⟩ := (mem_labels m f).mp (List.min_mem empty)
    obtain ⟨a,c,r,eq,dc,pa⟩ := least_split vf p lo
    obtain ⟨b,e,s,eq',de,pb⟩ := least_split vg ((deg m d).mp p) lo'
    have width : a.length = b.length := by
      rw [pa,pb]
      cases d with
      | zero => rfl
      | succ j => simp [pos m j p]
    generalize hm : m = z at *
    subst f g
    have shrink : (labels (a ++ c ++ r)).length < n := by
      simp only [labels_append, labels_cons, List.length_append, List.length_cons] at bound ⊢
      omega
    have reduced : a ++ c ++ r = b ++ e ++ s := by
      apply ih _ _ shrink (valid_promote vf) (valid_promote vg)
      · intro x k
        rw [promoted_pair vf.distinct, promoted_pair vg.distinct, deg]
      · intro x k h
        obtain ⟨hne,hpair⟩ := (promoted_pair vf.distinct x (k+1)).mp h
        have hlt := Nat.lt_of_le_of_ne (lo x ((mem_labels _ _).mpr ⟨_,hpair⟩)) (Ne.symm hne)
        rw [← left_promote a c r hlt, ← left_promote b e s hlt]
        exact pos x k hpair
    rw [List.append_assoc, List.append_assoc] at reduced
    obtain ⟨hab,hrs⟩ := List.append_inj reduced width
    obtain ⟨hce,hrs'⟩ := List.append_inj hrs (dc.trans de.symm)
    rw [hab,hce,hrs']

theorem separation {f g : Forest} (vf : Valid f) (vg : Valid g)
    (deg : ∀ x d, (x,d) ∈ contents f ↔ (x,d) ∈ contents g)
    (pos : ∀ x d, (x,d+1) ∈ contents f → left x f = left x g) : f = g :=
  separate_aux ((labels f).length + 1) f g (Nat.lt_succ_self _) vf vg deg pos


theorem degree_single_valued (s : List (Nat × Nat))
    (nd : (s.map Prod.fst).Nodup) (x d e : Nat) (u : (x,d) ∈ s) (v : (x,e) ∈ s) : d = e := by
  induction s with
  | nil => simp at u
  | cons p s ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp u with rfl | hu
    · rcases List.mem_cons.mp v with h | hv
      · exact (congrArg Prod.snd h).symm
      · exact (nd.1 (List.mem_map.mpr ⟨(x,e),hv,rfl⟩)).elim
    · rcases List.mem_cons.mp v with rfl | hv
      · exact (nd.1 (List.mem_map.mpr ⟨(x,d),hu,rfl⟩)).elim
      · exact ih nd.2 hu hv

/-- Alphabet and leaf-set equality plus a one-way match of each internal coordinate
already imply equality of the ordered forests. In particular, no left rank is supplied
for any leaf. -/
theorem separation_by_labels {f g : Forest} (vf : Valid f) (vg : Valid g)
    (alphabet : ∀ x, x ∈ labels f ↔ x ∈ labels g)
    (leafSet : ∀ x, x ∈ leaves f ↔ x ∈ leaves g)
    (internal : ∀ x d, (x,d+1) ∈ contents f →
      (x,d+1) ∈ contents g ∧ left x f = left x g) : f = g := by
  have forward (x d : Nat) (h : (x,d) ∈ contents f) : (x,d) ∈ contents g := by
    cases d with
    | zero => exact (mem_leaves x g).mp ((leafSet x).mp ((mem_leaves x f).mpr h))
    | succ k => exact (internal x k h).1
  apply separation vf vg _ (fun x d h ↦ (internal x d h).2)
  intro x d
  refine ⟨forward x d, ?_⟩
  intro hd
  have hx := (alphabet x).mpr ((mem_labels x g).mpr ⟨d,hd⟩)
  obtain ⟨e,he⟩ := (mem_labels x f).mp hx
  have eq := degree_single_valued (contents g) vg.distinct x d e hd (forward x e he)
  exact eq.symm ▸ he

/-- The alphabet need not be supplied separately if the two sets of internal triples
(label, positive degree, left rank) and the two sets of leaf labels agree. -/
theorem separation_by_signature {f g : Forest} (vf : Valid f) (vg : Valid g)
    (leafSet : ∀ x, x ∈ leaves f ↔ x ∈ leaves g)
    (triples : ∀ x d a, ((x,d+1) ∈ contents f ∧ left x f = a) ↔
      ((x,d+1) ∈ contents g ∧ left x g = a)) : f = g := by
  apply separation vf vg
  · intro x d
    cases d with
    | zero => rw [← mem_leaves, ← mem_leaves, leafSet]
    | succ k =>
      exact ⟨fun h ↦ ((triples x k _).mp ⟨h,rfl⟩).1, fun h ↦ ((triples x k _).mpr ⟨h,rfl⟩).1⟩
  · exact fun x d h ↦ ((triples x d _).mp ⟨h,rfl⟩).2.symm

end P32.Forest
