import Growth

/- Relabellings are required to preserve order only on labels of the input.
Thus this also covers standardisation and inverse standardisation on a finite alphabet. -/
namespace P32.Forest
open Tree

def relabel (φ : Nat → Nat) : Forest → Forest
  | [] => []
  | node x c :: r => node (φ x) (relabel φ c) :: relabel φ r

def StrictOn (φ : Nat → Nat) (f : Forest) : Prop :=
  ∀ x ∈ labels f, ∀ y ∈ labels f, x < y → φ x < φ y

theorem StrictOn.lt_iff {φ : Nat → Nat} {f : Forest} (h : StrictOn φ f)
    {x y : Nat} (hx : x ∈ labels f) (hy : y ∈ labels f) :
    φ x < φ y ↔ x < y := by
  refine ⟨?_,h x hx y hy⟩
  intro lt
  by_cases eq : x = y
  · subst y; omega
  · have := h y hy x hx
    omega

theorem StrictOn.eq_iff {φ : Nat → Nat} {f : Forest} (h : StrictOn φ f)
    {x y : Nat} (hx : x ∈ labels f) (hy : y ∈ labels f) :
    φ x = φ y ↔ x = y := by
  have := h.lt_iff hx hy
  have := h.lt_iff hy hx
  omega

theorem StrictOn.sub {φ : Nat → Nat} {f g : Forest} (h : StrictOn φ f)
    (s : ∀ x ∈ labels g, x ∈ labels f) : StrictOn φ g :=
  fun x hx y hy ↦ h x (s x hx) y (s y hy)

theorem relabel_length (φ : Nat → Nat) (f : Forest) : (relabel φ f).length = f.length := by
  induction f with
  | nil => simp [relabel]
  | cons u t ih => cases u; simp [relabel,ih]

theorem relabel_append (φ : Nat → Nat) (f g : Forest) :
    relabel φ (f ++ g) = relabel φ f ++ relabel φ g := by
  induction f with
  | nil => simp [relabel]
  | cons u t ih => cases u; simp [relabel,ih]

theorem roots_relabel (φ : Nat → Nat) (f : Forest) :
    roots (relabel φ f) = (roots f).map φ := by
  induction f with
  | nil => simp [relabel,roots]
  | cons u t ih => cases u; simp [relabel,roots_cons,ih]

theorem contents_relabel (φ : Nat → Nat) (f : Forest) :
    contents (relabel φ f) = (contents f).map (fun p ↦ (φ p.1,p.2)) := by
  induction f using contents.induct with
  | case1 => simp [relabel,contents]
  | case2 x c r ihc ihr =>
    simp only [relabel,contents,ihc,ihr,relabel_length,List.map_cons,List.map_append]

theorem labels_relabel (φ : Nat → Nat) (f : Forest) :
    labels (relabel φ f) = (labels f).map φ := by
  simp only [labels, contents_relabel, List.map_map]
  rfl

theorem leaves_relabel (φ : Nat → Nat) (f : Forest) :
    leaves (relabel φ f) = (leaves f).map φ := by
  simp only [leaves, contents_relabel, List.filter_map, List.map_map]
  rfl

theorem relabel_inverse_on {φ ψ : Nat → Nat} {f : Forest}
    (h : ∀ x ∈ labels f, ψ (φ x) = x) : relabel ψ (relabel φ f) = f := by
  induction f using contents.induct with
  | case1 => simp [relabel]
  | case2 x c r ihc ihr =>
    simp only [labels_cons, List.mem_cons, List.mem_append] at h
    rw [relabel, relabel, h x (Or.inl rfl), ihc, ihr]
    · exact fun y hy ↦ h y (Or.inr (Or.inr hy))
    · exact fun y hy ↦ h y (Or.inr (Or.inl hy))

theorem increasing_relabel {φ : Nat → Nat} {f : Forest}
    (inc : Increasing f) (h : StrictOn φ f) : Increasing (relabel φ f) := by
  induction f using contents.induct with
  | case1 => simp [relabel,Increasing]
  | case2 x c r ihc ihr =>
    rw [relabel,Increasing,contents_relabel]
    rw [Increasing] at inc
    have subc : ∀ y ∈ labels c, y ∈ labels (node x c :: r) :=
      fun y hy ↦ by simp [labels_cons,hy]
    have subr : ∀ y ∈ labels r, y ∈ labels (node x c :: r) :=
      fun y hy ↦ by simp [labels_cons,hy]
    refine ⟨?_, ihc inc.2.1 (h.sub subc), ihr inc.2.2 (h.sub subr)⟩
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact h x (by simp [labels_cons]) q.1 (subc _ (List.mem_map.mpr ⟨q,hq,rfl⟩)) (inc.1 q hq)

theorem valid_relabel {φ : Nat → Nat} {f : Forest}
    (v : Valid f) (h : StrictOn φ f) : Valid (relabel φ f) := by
  refine ⟨increasing_relabel v.inc h, ?_, ?_⟩
  · rw [labels_relabel,List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun hx hy ne he ↦ ne ((h.eq_iff hx hy).mp he)) v.distinct
  · rw [leaves_relabel,List.pairwise_map]
    have sub (x : Nat) (hx : x ∈ leaves f) : x ∈ labels f :=
      (mem_labels x f).mpr ⟨0,(mem_leaves x f).mp hx⟩
    exact List.Pairwise.imp_of_mem (fun hx hy ↦ h _ (sub _ hx) _ (sub _ hy)) v.ordered

theorem atLabel_relabel {φ : Nat → Nat} {f : Forest} {x : Nat}
    (h : ∀ y ∈ labels f, φ x ≤ φ y ↔ x ≤ y) :
    atLabel (φ x) (relabel φ f) = relabel φ (atLabel x f) := by
  induction f using contents.induct with
  | case1 => cases h1 : φ x <;> cases x <;> simp [relabel,atLabel,cut]
  | case2 m c r ihc ihr =>
    simp only [labels_cons,List.mem_cons,List.mem_append] at h
    rw [relabel, atLabel_cons, atLabel_cons]
    have eq := h m (Or.inl rfl)
    have ic := ihc (fun y hy ↦ h y (Or.inr (Or.inl hy)))
    have ir := ihr (fun y hy ↦ h y (Or.inr (Or.inr hy)))
    by_cases le : x ≤ m
    · rw [if_pos (eq.mpr le), if_pos le, relabel, ir]
    · rw [if_neg (fun ht ↦ le (eq.mp ht)), if_neg le, relabel_append, ic, ir]

theorem idxOf_relabel {φ : Nat → Nat} {l : List Nat} {x : Nat}
    (h : ∀ y ∈ l, φ y = φ x ↔ y = x) : (l.map φ).idxOf (φ x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons]
    have ht := ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))
    have he := h y (by simp)
    by_cases eq : y = x
    · simp [eq]
    · have ne : φ y ≠ φ x := fun e ↦ eq (he.mp e)
      simp [beq_eq_false_iff_ne.mpr ne, beq_eq_false_iff_ne.mpr eq, ht]

theorem left_relabel {φ : Nat → Nat} {f : Forest} {x : Nat}
    (h : StrictOn φ f) (hx : x ∈ labels f) : left (φ x) (relabel φ f) = left x f := by
  have le (y : Nat) (hy : y ∈ labels f) : φ x ≤ φ y ↔ x ≤ y := by
    have := h.lt_iff hy hx
    omega
  rw [left,left,atLabel_relabel le,roots_relabel]
  exact idxOf_relabel (fun _ hy ↦ h.eq_iff ((roots_atLabel_sublist x f).subset hy) hx)

theorem degree_relabel {φ : Nat → Nat} {f : Forest} {x d : Nat}
    (h : StrictOn φ f) (hx : x ∈ labels f) :
    (φ x,d) ∈ contents (relabel φ f) ↔ (x,d) ∈ contents f := by
  rw [contents_relabel, List.mem_map]
  constructor
  · rintro ⟨⟨y,k⟩, hmem, eq⟩
    have hy := (mem_labels y f).mpr ⟨k,hmem⟩
    have hxy : y = x := (h.eq_iff hy hx).mp (congrArg Prod.fst eq)
    have hd : k = d := congrArg Prod.snd eq
    subst x d
    exact hmem
  · exact fun hm ↦ ⟨(x,d),hm,rfl⟩

theorem relabel_grow {φ : Nat → Nat} {k : Key} {f : Forest} (m : Nat)
    (hk : k.legal f.length) :
    relabel φ (grow m k f) = grow (φ m) k (relabel φ f) := by
  have hi : Insertion (φ m) k (relabel φ f) (relabel φ (grow m k f)) := by
    generalize he : grow m k f = g
    have h := grow_insertion m hk
    rw [he] at h
    obtain ⟨a,c,r,rfl,rfl,rfl,hleaf⟩ := h
    refine ⟨relabel φ a, relabel φ c, relabel φ r, ?_, ?_, ?_, ?_⟩
    · rw [relabel_append, relabel_append]
    · rw [relabel_append, relabel]
    · rw [relabel_length,relabel_length]
    · intro hc
      have ec := congrArg List.length hc
      rw [relabel_length] at ec
      rw [hleaf (List.eq_nil_of_length_eq_zero ec), relabel]
  exact hi.spec.2.symm

/-- Exact original numeric operation. The root 0 is omitted and stays fixed. -/
def growOne (k : Key) (f : Forest) : Forest := grow 1 k (relabel Nat.succ f)

def recoverOne (g : Forest) : Forest × Key :=
  let p := recover 1 g
  (relabel Nat.pred p.1, p.2)

theorem strict_succ (f : Forest) : StrictOn Nat.succ f :=
  fun _ _ _ _ h ↦ Nat.succ_lt_succ h

theorem above_succ {f : Forest} (hf : above 0 f) : above 1 (relabel Nat.succ f) := by
  intro x hx
  rw [labels_relabel] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact Nat.succ_lt_succ (hf y hy)

theorem above_pred {f : Forest} (hf : above 1 f) : above 0 (relabel Nat.pred f) := by
  intro x hx
  rw [labels_relabel] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have := hf y hy
  rw [Nat.pred_eq_sub_one]
  omega

theorem growOne_recoverOne {k : Key} {f : Forest}
    (vf : Valid f) (hf : above 0 f) (hk : k.legal f.length) :
    Valid (growOne k f) ∧ leastLabel 1 (growOne k f) ∧ recoverOne (growOne k f) = (f,k) := by
  have hs : k.legal (relabel Nat.succ f).length := by rw [relabel_length]; exact hk
  obtain ⟨v,l,eq⟩ := grow_recover (valid_relabel vf (strict_succ f)) (above_succ hf) hs
  refine ⟨v,l,?_⟩
  unfold recoverOne growOne
  rw [eq]
  exact Prod.ext (relabel_inverse_on (fun x _ ↦ Nat.pred_succ x)) rfl

theorem recoverOne_growOne {g : Forest} (vg : Valid g) (lo : leastLabel 1 g) :
    let p := recoverOne g
    Valid p.1 ∧ above 0 p.1 ∧ p.2.legal p.1.length ∧ growOne p.2 p.1 = g := by
  obtain ⟨f,k,vf,hi,h⟩ := exists_insertion vg lo
  have strict : StrictOn Nat.pred f := by
    intro x hx y _ lt
    have := hi x hx
    simp only [Nat.pred_eq_sub_one]
    omega
  have back : relabel Nat.succ (relabel Nat.pred f) = f := by
    apply relabel_inverse_on
    intro x hx
    have := hi x hx
    exact Nat.succ_pred_eq_of_pos (by omega)
  unfold recoverOne
  rw [h.recover_eq hi]
  refine ⟨valid_relabel vf strict,above_pred hi,?_,?_⟩
  · change k.legal (relabel Nat.pred f).length
    rw [relabel_length]; exact h.spec.1
  · change grow 1 k (relabel Nat.succ (relabel Nat.pred f)) = g
    rw [back,h.spec.2]

theorem growOne_injective {k k' : Key} {f f' : Forest}
    (vf : Valid f) (hi : above 0 f) (hk : k.legal f.length)
    (vf' : Valid f') (hi' : above 0 f') (hk' : k'.legal f'.length)
    (heq : growOne k f = growOne k' f') : f = f' ∧ k = k' := by
  have e1 := (growOne_recoverOne vf hi hk).2.2
  rw [heq, (growOne_recoverOne vf' hi' hk').2.2] at e1
  exact Prod.mk.inj e1.symm

theorem growOne_old_coordinate {k : Key} {f : Forest} {x d : Nat}
    (hf : above 0 f) (hk : k.legal f.length) (hx : (x,d) ∈ contents f) :
    (x+1,d) ∈ contents (growOne k f) ∧ left (x+1) (growOne k f) = left x f := by
  have hx' := (mem_labels x f).mpr ⟨d,hx⟩
  have pos := Nat.succ_lt_succ (hf x hx')
  have hs : k.legal (relabel Nat.succ f).length := by rw [relabel_length]; exact hk
  have h := grow_insertion 1 hs
  refine ⟨h.contents_iff.mpr (Or.inl ((degree_relabel (strict_succ _) hx').mpr hx)), ?_⟩
  exact (h.old_left pos).trans (left_relabel (strict_succ _) hx')

theorem growOne_labels {k : Key} {f : Forest} (hk : k.legal f.length) (x : Nat) :
    x ∈ labels (growOne k f) ↔ x = 1 ∨ ∃ y ∈ labels f, y + 1 = x := by
  have hs : k.legal (relabel Nat.succ f).length := by rw [relabel_length]; exact hk
  have edge := grow_insertion 1 hs
  rw [growOne,mem_labels]
  constructor
  · rintro ⟨d,hd⟩
    rcases edge.contents_iff.mp hd with h | h
    · have hx := (mem_labels x _).mpr ⟨d,h⟩
      rw [labels_relabel] at hx
      exact Or.inr (List.mem_map.mp hx)
    · exact Or.inl h.1
  · rintro (rfl | h)
    · exact ⟨k.width, edge.contents_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
    · have hx : x ∈ labels (relabel Nat.succ f) := by
        rw [labels_relabel]
        exact List.mem_map.mpr h
      obtain ⟨d,hd⟩ := (mem_labels _ _).mp hx
      exact ⟨d,edge.contents_iff.mpr (Or.inl hd)⟩

/-- Callan trees of size n represented by their ordered list of root subtrees. -/
structure Callan (n : Nat) (f : Forest) : Prop where
  valid : Valid f
  alphabet : ∀ x, x ∈ labels f ↔ 1 ≤ x ∧ x ≤ n

theorem Callan.positive {n : Nat} {f : Forest} (v : Callan n f) : above 0 f :=
  fun x hx ↦ ((v.alphabet x).mp hx).1

theorem Callan.grow {n : Nat} {f : Forest} {k : Key} (v : Callan n f)
    (hk : k.legal f.length) : Callan (n+1) (growOne k f) := by
  refine ⟨(growOne_recoverOne v.valid v.positive hk).1, ?_⟩
  intro x
  rw [growOne_labels hk]
  constructor
  · rintro (rfl | ⟨y,hy,rfl⟩)
    · omega
    · have := (v.alphabet y).mp hy
      omega
  · intro hx
    by_cases eq : x = 1
    · exact Or.inl eq
    · exact Or.inr ⟨x-1,(v.alphabet _).mpr (by omega),by omega⟩

theorem Callan.recover {n : Nat} {g : Forest} (v : Callan (n+1) g) :
    let p := recoverOne g
    Callan n p.1 ∧ p.2.legal p.1.length ∧ growOne p.2 p.1 = g := by
  have least : leastLabel 1 g := ⟨(v.alphabet 1).mpr (by omega),
    fun x hx ↦ ((v.alphabet x).mp hx).1⟩
  obtain ⟨vf,hi,hk,eq⟩ := recoverOne_growOne v.valid least
  refine ⟨⟨vf,?_⟩,hk,eq⟩
  intro x
  have alb := v.alphabet (x+1)
  rw [← eq, growOne_labels hk] at alb
  constructor
  · intro hx
    have h1 := hi x hx
    have h2 := alb.mp (Or.inr ⟨x,hx,rfl⟩)
    omega
  · intro h
    rcases alb.mpr (by omega) with he | ⟨y,hy,he⟩
    · omega
    · have ey : y = x := by omega
      exact ey ▸ hy

theorem Callan.unique_parent {n : Nat} {g : Forest} (v : Callan (n+1) g) :
    ∃ f k, Callan n f ∧ k.legal f.length ∧ growOne k f = g ∧
      ∀ f' k', Callan n f' → Key.legal (List.length f') k' →
        growOne k' f' = g → f' = f ∧ k' = k := by
  obtain ⟨vf,hk,eq⟩ := v.recover
  refine ⟨_,_,vf,hk,eq,?_⟩
  intro f' k' vf' hk' eq'
  exact growOne_injective vf'.valid vf'.positive hk' vf.valid vf.positive hk
    (eq'.trans eq.symm)

theorem callan_empty : Callan 0 [] := by
  constructor
  · constructor <;> simp [Increasing,labels,leaves,contents]
  · intro x
    simp [labels,contents]
    omega

theorem Callan.empty {f : Forest} (v : Callan 0 f) : f = [] := by
  cases f with
  | nil => rfl
  | cons u r =>
    cases u with
    | node x c =>
      have := (v.alphabet x).mp (by simp [labels_cons])
      omega

theorem empty_no_parent (k : Key) (f : Forest) (hk : k.legal f.length) :
    growOne k f ≠ [] := by
  have hx := (growOne_labels hk 1).mpr (Or.inl rfl)
  intro he
  simp [he,labels,contents] at hx

theorem growOne_block_shape {f : Forest} {a j : Nat} (hf : above 0 f)
    (hk : (Key.block a j).legal f.length) :
    let g := growOne (.block a j) f
    left 1 g = a-1 ∧ (1,j) ∈ contents g ∧ g.length = f.length - j + 1 ∧
      g.length - (left 1 g + 1) = f.length - (a-1+j) ∧ leaves g = (leaves f).map Nat.succ := by
  have hs : (Key.block a j).legal (relabel Nat.succ f).length := by
    rw [relabel_length]
    exact hk
  simpa only [relabel_length, leaves_relabel, growOne] using block_shape (above_succ hf) hs

theorem growOne_leaf_shape (f : Forest) :
    growOne .leaf f = node 1 [] :: relabel Nat.succ f ∧
      (growOne .leaf f).length = f.length + 1 ∧
      leaves (growOne .leaf f) = 1 :: (leaves f).map Nat.succ := by
  simp [growOne, grow, relabel_length, leaves_cons, leaves_relabel]

end P32.Forest
