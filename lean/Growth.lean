import Separation

/- Growth on planar forests, after relabelling the old vertices. The virtual root is absent.
The key is one-based. This is a tree-side correctness theorem, not an implementation of
the direct word rule. -/
namespace P32.Forest
open Tree

inductive Key where
  | leaf
  | block (a j : Nat)
  deriving DecidableEq, Repr

def Key.legal (n : Nat) : Key → Prop
  | .leaf => True
  | .block a j => 1 ≤ a ∧ 1 ≤ j ∧ a - 1 + j ≤ n

def Key.ofSlot (l d : Nat) : Key :=
  if d = 0 then .leaf else .block (l+1) d

def Key.width : Key → Nat
  | .leaf => 0
  | .block _ j => j

def Key.offset : Key → Nat
  | .leaf => 0
  | .block a _ => a-1

theorem Key.width_ofSlot (l d : Nat) : (Key.ofSlot l d).width = d := by
  by_cases hd : d = 0 <;> simp [Key.ofSlot, hd, Key.width]

def grow (m : Nat) (k : Key) (f : Forest) : Forest :=
  match k with
  | .leaf => node m [] :: f
  | .block a j =>
    let t := f.drop (a-1)
    f.take (a-1) ++ node m (t.take j) :: t.drop j

def above (m : Nat) (f : Forest) : Prop := ∀ x ∈ labels f, m < x

def leastLabel (m : Nat) (f : Forest) : Prop :=
  m ∈ labels f ∧ ∀ x ∈ labels f, m ≤ x

/-- A structural insertion. For a leaf the prefix must be empty. -/
def Insertion (m : Nat) (k : Key) (f g : Forest) : Prop :=
  ∃ a c r : Forest, f = a ++ c ++ r ∧ g = a ++ node m c :: r ∧
    k = Key.ofSlot a.length c.length ∧ (c = [] → a = [])

/-- Read the minimum node's former coordinates and promote its children in order. -/
def recover (m : Nat) (g : Forest) : Forest × Key :=
  (cut m g, Key.ofSlot (left m g) (((contents g).lookup m).getD 0))

theorem grow_insertion {k : Key} {f : Forest} (m : Nat) (hk : k.legal f.length) :
    Insertion m k f (grow m k f) := by
  cases k with
  | leaf => exact ⟨[],[],f,rfl,rfl,rfl,fun _ ↦ rfl⟩
  | block a j =>
    rw [Key.legal] at hk
    let t := f.drop (a-1)
    have pos : 0 < j := hk.2.1
    have len : (t.take j).length = j := by
      simp only [t, List.length_take, List.length_drop]
      omega
    refine ⟨f.take (a-1), t.take j, t.drop j, ?_, rfl, ?_, ?_⟩
    · rw [List.append_assoc, List.take_append_drop]
      exact (List.take_append_drop _ _).symm
    · rw [Key.ofSlot, len, if_neg (by omega), List.length_take]
      congr 1
      omega
    · intro hc
      rw [hc] at len
      simp at len
      omega

theorem Insertion.spec {m : Nat} {k : Key} {f g : Forest} (h : Insertion m k f g) :
    k.legal f.length ∧ grow m k f = g := by
  obtain ⟨a,c,r,rfl,rfl,rfl,hleaf⟩ := h
  by_cases hc : c = []
  · have ha := hleaf hc
    subst c a
    exact ⟨True.intro,rfl⟩
  · have pos : c.length ≠ 0 := fun eq ↦ hc (List.eq_nil_of_length_eq_zero eq)
    rw [Key.ofSlot, if_neg pos]
    constructor
    · rw [Key.legal, List.length_append, List.length_append]
      omega
    · simp only [grow, Nat.add_sub_cancel, List.append_assoc, List.take_left, List.drop_left]

theorem Insertion.valid {m : Nat} {k : Key} {f g : Forest} (h : Insertion m k f g)
    (vf : Valid f) (hi : above m f) : Valid g := by
  obtain ⟨a,c,r,rfl,rfl,rfl,hleaf⟩ := h
  rw [List.append_assoc] at vf hi
  obtain ⟨inc,nd,ord⟩ := vf
  have fresh : m ∉ labels (a ++ (c ++ r)) := fun hm ↦ Nat.lt_irrefl m (hi m hm)
  constructor
  · rw [increasing_append, Increasing]
    rw [increasing_append, increasing_append] at inc
    refine ⟨inc.1, ?_, inc.2.1, inc.2.2⟩
    intro p hp
    apply hi
    rw [labels_append, labels_append]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
  · rw [labels_append, labels_cons]
    rw [labels_append, labels_append] at nd fresh
    apply (List.pairwise_middle (fun h ↦ Ne.symm h)).mpr
    exact List.nodup_cons.mpr ⟨fresh,nd⟩
  · by_cases hc : c = []
    · have ha := hleaf hc
      subst c a
      simp only [List.nil_append] at hi ord ⊢
      rw [leaves_cons, if_pos rfl, List.pairwise_cons]
      exact ⟨fun x hx ↦ hi x ((mem_labels x r).mpr ⟨0, (mem_leaves x r).mp hx⟩),ord⟩
    · rw [leaves_append, leaves_cons, if_neg hc]
      rw [leaves_append, leaves_append] at ord
      exact ord

theorem Insertion.contents_iff {m x d : Nat} {k : Key} {f g : Forest}
    (h : Insertion m k f g) :
    (x,d) ∈ contents g ↔ (x,d) ∈ contents f ∨
      (x = m ∧ d = k.width) := by
  obtain ⟨a,c,r,rfl,rfl,rfl,hleaf⟩ := h
  rw [Key.width_ofSlot]
  simp only [contents_append, contents, List.mem_append, List.mem_cons, Prod.mk.injEq]
  grind

theorem Insertion.old_left {m x : Nat} {k : Key} {f g : Forest}
    (h : Insertion m k f g) (hx : m < x) : left x g = left x f := by
  obtain ⟨a,c,r,rfl,rfl,_⟩ := h
  exact left_promote a c r hx

theorem Insertion.least {m : Nat} {k : Key} {f g : Forest}
    (h : Insertion m k f g) (hi : above m f) : leastLabel m g := by
  obtain ⟨a,c,r,rfl,rfl,_⟩ := h
  simp only [above, labels_append, List.mem_append] at hi
  simp only [leastLabel, labels_append, labels_cons, List.mem_append, List.mem_cons]
  constructor
  · exact Or.inr (Or.inl trivial)
  · intro x hx
    rcases hx with h | rfl | h | h
    · exact Nat.le_of_lt (hi x (Or.inl (Or.inl h)))
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (hi x (Or.inl (Or.inr h)))
    · exact Nat.le_of_lt (hi x (Or.inr h))

theorem Insertion.new_slot {m : Nat} {k : Key} {f g : Forest}
    (h : Insertion m k f g) (hi : above m f) :
    left m g = k.offset ∧ (contents g).lookup m = some k.width ∧
      g.length + k.width = f.length + 1 ∧ k.offset < g.length := by
  obtain ⟨a,c,r,rfl,rfl,rfl,hleaf⟩ := h
  have ha : above m a := by
    intro x hx
    apply hi
    rw [labels_append, labels_append]
    exact List.mem_append_left _ (List.mem_append_left _ hx)
  have off : (Key.ofSlot a.length c.length).offset = a.length := by
    by_cases hc : c = []
    · simp [hleaf hc, hc, Key.ofSlot, Key.offset]
    · simp [Key.ofSlot, hc, Key.offset]
  rw [left_insert_min m a c r ha, off, Key.width_ofSlot]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [contents_append, contents]
    apply List.lookup_eq_some_iff.mpr
    refine ⟨contents a, contents c ++ contents r, rfl, ?_⟩
    intro p hp
    exact bne_iff_ne.mpr (Nat.ne_of_lt (ha p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩)))
  · simp only [List.length_append, List.length_cons]
    omega
  · simp only [List.length_append, List.length_cons]
    omega

theorem Insertion.recover_eq {m : Nat} {k : Key} {f g : Forest}
    (h : Insertion m k f g) (hi : above m f) : recover m g = (f,k) := by
  obtain ⟨hl,hd,_⟩ := h.new_slot hi
  have hk := h.spec.1
  have eq : Key.ofSlot k.offset k.width = k := by
    cases k with
    | leaf => rfl
    | block a j =>
      rw [Key.legal] at hk
      change (if j = 0 then Key.leaf else Key.block (a-1+1) j) = Key.block a j
      rw [if_neg (show j ≠ 0 by omega)]
      congr 1
      omega
  rw [recover, hl, hd, Option.getD_some, eq]
  obtain ⟨a,c,r,rfl,rfl,_⟩ := h
  rw [cut_promote a c r (Nat.le_refl m)]
  have er := atLabel_of_lower_bound (m+1) (a ++ c ++ r) hi
  rw [atLabel] at er
  rw [er]

theorem Insertion.leaves_eq {m : Nat} {k : Key} {f g : Forest}
    (h : Insertion m k f g) :
    leaves g = if k = .leaf then m :: leaves f else leaves f := by
  obtain ⟨a,c,r,rfl,rfl,rfl,hleaf⟩ := h
  by_cases hc : c = []
  · have ha := hleaf hc
    subst a c
    simp [Key.ofSlot, leaves_cons]
  · have he : Key.ofSlot a.length c.length = Key.block (a.length + 1) c.length := by
      simp [Key.ofSlot,hc]
    rw [he]
    simp [leaves_append, leaves_cons, hc, List.append_assoc]

/-- The least label in any valid nonempty forest has a unique legal predecessor. -/
theorem exists_insertion {m : Nat} {g : Forest}
    (vg : Valid g) (least : leastLabel m g) :
    ∃ f k, Valid f ∧ above m f ∧ Insertion m k f g := by
  obtain ⟨d,hd⟩ := (mem_labels m g).mp least.1
  obtain ⟨a,c,r,eq,dc,pa⟩ := least_split vg hd least.2
  subst g
  refine ⟨a ++ c ++ r, Key.ofSlot a.length c.length, valid_promote vg, ?_,
    a,c,r,rfl,rfl,rfl,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := (mem_labels x _).mp hx
    obtain ⟨hne,hp⟩ := (promoted_pair vg.distinct x j).mp hj
    exact Nat.lt_of_le_of_ne (least.2 x ((mem_labels x _).mpr ⟨j,hp⟩)) (Ne.symm hne)
  · intro hc
    subst c
    have zero : d = 0 := dc.symm
    rw [if_pos zero] at pa
    exact List.eq_nil_of_length_eq_zero pa

theorem grow_recover {m : Nat} {k : Key} {f : Forest}
    (vf : Valid f) (hi : above m f) (hk : k.legal f.length) :
    Valid (grow m k f) ∧ leastLabel m (grow m k f) ∧ recover m (grow m k f) = (f,k) := by
  have h := grow_insertion m hk
  exact ⟨h.valid vf hi, h.least hi, h.recover_eq hi⟩

theorem recover_grow {m : Nat} {g : Forest} (vg : Valid g) (h : leastLabel m g) :
    let p := recover m g
    Valid p.1 ∧ above m p.1 ∧ p.2.legal p.1.length ∧ grow m p.2 p.1 = g := by
  obtain ⟨f,k,vf,hi,edge⟩ := exists_insertion vg h
  rw [edge.recover_eq hi]
  exact ⟨vf,hi,edge.spec⟩

theorem grow_injective {m : Nat} {k k' : Key} {f f' : Forest}
    (hi : above m f) (hk : k.legal f.length) (hi' : above m f') (hk' : k'.legal f'.length)
    (heq : grow m k f = grow m k' f') : f = f' ∧ k = k' := by
  have e1 := (grow_insertion m hk).recover_eq hi
  rw [heq, (grow_insertion m hk').recover_eq hi'] at e1
  exact (Prod.mk.inj e1.symm)

theorem legal_block_iff (n a j : Nat) :
    (Key.block a j).legal n ↔ 1 ≤ j ∧ j ≤ n ∧ 1 ≤ a ∧ a ≤ n-j+1 := by
  rw [Key.legal]
  omega

theorem legal_empty_iff (k : Key) : k.legal 0 ↔ k = .leaf := by
  cases k with
  | leaf => simp [Key.legal]
  | block a j => rw [legal_block_iff]; simp; omega

/-- For a block, the new node has j children, with a-1 roots to its left and
the unselected suffix on its right. Leaf labels and their order do not change. -/
theorem block_shape {m a j : Nat} {f : Forest}
    (hi : above m f) (hk : (Key.block a j).legal f.length) :
    let g := grow m (.block a j) f
    left m g = a-1 ∧ (m,j) ∈ contents g ∧
      g.length = f.length - j + 1 ∧
      g.length - (left m g + 1) = f.length - (a-1+j) ∧ leaves g = leaves f := by
  have edge := grow_insertion m hk
  obtain ⟨hl,_,hlen,_⟩ := edge.new_slot hi
  simp only [Key.offset, Key.width] at hl hlen
  rw [Key.legal] at hk
  refine ⟨hl, edge.contents_iff.mpr (Or.inr ⟨rfl,rfl⟩), ?_, ?_, ?_⟩
  · omega
  · omega
  · simpa using edge.leaves_eq

/-- Recover is the unique parent and key, with no caller-supplied minimum label. -/
theorem recover_nonempty {g : Forest} (vg : Valid g) (ne : g ≠ []) :
    ∃ m f k, leastLabel m g ∧ recover m g = (f,k) ∧ Valid f ∧ above m f ∧
      k.legal f.length ∧ grow m k f = g ∧
      ∀ m' f' k', above m' f' → Key.legal (List.length f') k' → grow m' k' f' = g →
        m' = m ∧ f' = f ∧ k' = k := by
  have hn : labels g ≠ [] := by
    obtain ⟨x,hx⟩ := exists_leaf g ne
    have h := (mem_labels x g).mpr ⟨0, (mem_leaves _ _).mp hx⟩
    intro eq
    simp [eq] at h
  let m := (labels g).min hn
  have lo : leastLabel m g := ⟨List.min_mem hn,fun _ hx ↦ List.min_le_of_mem hx⟩
  obtain ⟨f,k,vf,hi,h⟩ := exists_insertion vg lo
  refine ⟨m,f,k,lo,h.recover_eq hi,vf,hi,h.spec.1,h.spec.2,?_⟩
  intro m' f' k' hi' hk' heq
  have lo' := (grow_insertion m' hk').least hi'
  rw [heq] at lo'
  have heqm := Nat.le_antisymm (lo'.2 m lo.1) (lo.2 m' lo'.1)
  subst m'
  exact ⟨rfl,grow_injective hi' hk' hi h.spec.1 (heq.trans h.spec.2.symm)⟩

end P32.Forest
