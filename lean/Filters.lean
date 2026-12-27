import Signature
import Weight
import Step
import Align
import PsiStandard

/-! Necessary conditions for the word-only prefix filters in the word-rule paper.
All forests are proof objects only. The remaining letters are given in arbitrary order. -/
namespace P32.Filters

open Word Forest Bijection Position Signature

variable {w v p r remaining : List Nat} {x a j i : Nat}

/-- The last letter placed creates an ascent precisely in this case. -/
def Rise (p : List Nat) (x : Nat) : Prop :=
  ∃ q y, p = q ++ [y] ∧ y < x

theorem same_prefix {q s : List Nat} (hd : (p ++ x :: r).Nodup)
    (he : p ++ x :: r = q ++ x :: s) : p = q := by
  have h : x ∉ p := fun hx ↦ (List.nodup_append.mp hd).2.2 x hx x (by simp) rfl
  have hq : x ∉ q := by
    rw [he] at hd
    exact fun hx ↦ (List.nodup_append.mp hd).2.2 x hx x (by simp) rfl
  rcases List.append_eq_append_iff.mp he with ⟨t,ht,hu⟩ | ⟨t,ht,hu⟩
  · cases t with
    | nil => simp [ht]
    | cons y ys =>
      have hy := (List.cons.inj hu).1
      exact (hq (by simp [ht,hy])).elim
  · cases t with
    | nil => simp [ht]
    | cons y ys =>
      have hy := (List.cons.inj hu).1
      exact (h (by simp [ht,hy])).elim

theorem rise_iff (hd : (p ++ x :: r).Nodup) :
    x ∈ tops (p ++ x :: r) ↔ Rise p x := by
  rw [mem_tops]
  constructor
  · rintro ⟨l,s,y,he,hy⟩
    exact ⟨l,y,same_prefix (s := s) hd (by simpa using he),hy⟩
  · rintro ⟨l,y,rfl,hy⟩
    exact ⟨l,r,y,by simp,hy⟩

theorem late_letter (hd : (p ++ x :: r).Nodup) {m : Nat} (hm : m ∈ r) :
    ∃ y ∈ x :: r, y ≠ m ∧ (m ∈ tops (p ++ x :: r) ↔ y < m) := by
  obtain ⟨b,c,rfl⟩ := List.mem_iff_append.mp hm
  let s := x :: b
  have hn : s ≠ [] := by simp [s]
  let y := s.getLast hn
  have he : s.dropLast ++ [y] = s := List.dropLast_concat_getLast hn
  have hw : p ++ x :: (b ++ m :: c) = (p ++ s.dropLast ++ [y]) ++ m :: c := by
    rw [List.append_assoc p s.dropLast,he,List.append_assoc]
    rfl
  have hy : y ∈ s := List.getLast_mem hn
  have hys : y ∈ x :: (b ++ m :: c) := by
    change y ∈ (x :: b) ++ (m :: c)
    exact List.mem_append_left _ hy
  rw [hw] at hd ⊢
  have hne : y ≠ m :=
    (List.nodup_append.mp hd).2.2 y (by simp) m (by simp)
  refine ⟨y,hys,hne,?_⟩
  rw [rise_iff hd]
  constructor
  · rintro ⟨l,z,hz,h⟩
    have hyz := congrArg List.getLast? hz
    simp only [List.getLast?_concat,Option.some.injEq] at hyz
    rwa [hyz]
  · exact fun h ↦ ⟨_,y,rfl,h⟩

/-- Both forced-letter tests before placing x, with no order assumption on unused. -/
theorem forced (hd : (p ++ x :: r).Nodup) (hp : remaining.Perm (x :: r)) :
    (∀ m, remaining.min? = some m → m ∈ tops (p ++ x :: r) → x = m) ∧
    (∀ m, remaining.max? = some m → m ∉ tops (p ++ x :: r) → x = m) := by
  constructor
  · intro m hm ht
    obtain ⟨hmem,hlo⟩ := List.min?_eq_some_iff.mp hm
    rcases List.mem_cons.mp (hp.mem_iff.mp hmem) with he|hr
    · exact he.symm
    obtain ⟨y,hy,_,hs⟩ := late_letter hd hr
    exact (Nat.not_lt.mpr (hlo y (hp.mem_iff.mpr hy)) (hs.mp ht)).elim
  · intro m hm ht
    obtain ⟨hmem,hhi⟩ := List.max?_eq_some_iff.mp hm
    rcases List.mem_cons.mp (hp.mem_iff.mp hmem) with he|hr
    · exact he.symm
    obtain ⟨y,hy,hne,hs⟩ := late_letter hd hr
    exact (ht (hs.mpr (Nat.lt_of_le_of_ne (hhi y (hp.mem_iff.mpr hy)) hne))).elim

/-- A new third letter cannot complete a forbidden pattern with any remaining letter. -/
theorem third_item (h : ¬Bad (p ++ x :: r)) (hp : remaining.Perm r)
    {l b : List Nat} {s t z : Nat} (he : p ++ [x] = l ++ [s,t] ++ b)
    (hz : z ∈ remaining) (hxs : x < s) (hst : s < t) : z ≤ t := by
  have hut : t ≠ x := by omega
  have hpre : ∃ q, p = l ++ [s,t] ++ q := by
    by_cases hnil : b = []
    · subst b
      have hh := congrArg List.getLast? he
      simp [List.getLast?_append] at hh
      omega
    · refine ⟨b.dropLast,?_⟩
      rw [← List.dropLast_concat_getLast hnil,← List.append_assoc] at he
      apply List.append_inj_left he
      have := congrArg List.length he
      simp at this ⊢
      omega
  obtain ⟨q,rfl⟩ := hpre
  obtain ⟨c,d,rfl⟩ := List.mem_iff_append.mp (hp.mem_iff.mp hz)
  by_cases hzt : z ≤ t
  · exact hzt
  · exact (h ⟨l,q,c,d,s,t,x,z,by simp,hxs,hst,by omega⟩).elim

theorem k_bounds (w : List Nat) :
    k w ≤ w.length ∧ (w ≠ [] → 1 ≤ k w) := by
  induction w with
  | nil => simp [k]
  | cons a w ih =>
    rw [k,List.length_cons]
    split
    · exact ⟨by omega,fun _ ↦ by omega⟩
    · next h =>
      have hn : w ≠ [] := by intro he; simp [he] at h
      exact ⟨by omega,fun _ ↦ ih.2 hn⟩

/-- Exactly the same prefix letters remain records after replacing a nonempty
suffix by its minimum. The identity counts the contributions without subtraction. -/
theorem fixed_count {m : Nat} (p : List Nat) (hp : remaining.Perm r)
    (hm : remaining.min? = some m) : k (p ++ r) + 1 = k (p ++ [m]) + k r := by
  obtain ⟨hmem,hlo⟩ := List.min?_eq_some_iff.mp hm
  induction p with
  | nil => simp [k, Nat.add_comm]
  | cons a p ih =>
    have he : (∀ y ∈ p ++ r, a < y) ↔ (∀ y ∈ p ++ [m], a < y) := by
      simp only [List.forall_mem_append,List.forall_mem_singleton]
      exact ⟨fun h ↦ ⟨h.1,h.2 _ (hp.mem_iff.mp hmem)⟩,
        fun h ↦ ⟨h.1,fun y hy ↦ Nat.lt_of_lt_of_le h.2 (hlo y (hp.mem_iff.mpr hy))⟩⟩
    simp only [List.cons_append,k]
    by_cases h : ∀ y ∈ p ++ r, a < y
    · rw [if_pos h,if_pos (he.mp h)]
      omega
    · rw [if_neg h,if_neg (mt he.mpr h)]
      exact ih

theorem record_interval {m : Nat} (p : List Nat) (hp : remaining.Perm r)
    (hm : remaining.min? = some m) :
    let fixed := k (p ++ [m]) - 1
    fixed + 1 ≤ k (p ++ r) ∧ k (p ++ r) ≤ fixed + remaining.length := by
  have hn : r ≠ [] := by
    intro he
    have hh : remaining = [] := List.Perm.eq_nil (he ▸ hp)
    simp [hh] at hm
  have hk := k_bounds r
  have hkr := hk.2 hn
  have hl := hp.length_eq
  have he := fixed_count p hp hm
  have hf := (k_bounds (p ++ [m])).2 (by simp)
  dsimp only
  omega

theorem psi_desc {t : Nat} {b : Tree} (h : Psi t w b) : Describes w (child b) := by
  induction h with
  | empty => exact describes_empty
  | step valid least l r ihl ihr =>
    have hm := turn_matches r.good r.spec
    exact describes_step valid least l.spec r.spec ihl ihr hm
      (weightSum_turn r.good r.spec (turn_spec r.good r.spec).1 ihr hm)

theorem represented (ha : admissible w = true) (hne : w ≠ []) :
    ∃ f, Represents w f := by
  obtain ⟨hp,hok⟩ := (admissible_iff w).mp ha
  obtain ⟨f,⟨h,_⟩,callan,_⟩ := standard_forward hp hok
  obtain ⟨_,_,hv,_,hc,hl,_⟩ := h.sorted_spec hne
  have hd := psi_desc h
  refine ⟨relabel Nat.succ f,hne,hv,?_,?_,hc,hd.coords,hd.onto,hd.inj⟩
  · intro x
    rw [labels_relabel,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have := (callan.alphabet y).mp hy
      omega
    · intro hx
      exact ⟨x-1,(callan.alphabet _).mpr (by omega),by omega⟩
  · intro x
    rw [hl,mem_tops,or_comm]

theorem stored_edge (ha : accepts w (.segment a j) v = true) :
    ∃ f g, Represents w f ∧ Represents v g ∧ Insertion 2 (.block a j) (relabel Nat.succ f) g := by
  have hp := ha
  simp only [accepts,Bool.and_eq_true,List.isPerm_iff,beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨had,hbd⟩,_⟩,_⟩,⟨⟨⟨hp,_⟩,_⟩,_⟩⟩ := hp
  have hne : w ≠ [] := by
    intro h
    subst w
    rw [no_segment_empty] at ha
    contradiction
  have hn : v ≠ [] := by
    have := hp.length_eq
    intro h
    simp [h] at this
  obtain ⟨f,hf⟩ := represented had hne
  obtain ⟨g,hg⟩ := represented hbd hn
  obtain ⟨hleg,he⟩ := (accepts_iff_grow hf hg had hbd).mp ha
  refine ⟨f,g,hf,hg,?_⟩
  rw [he]
  exact grow_insertion 2 (by rw [relabel_length]; exact hleg)

/-- The candidate from the source word, or the new mark 2 in forward generation.
Int arithmetic makes the signed step literal, including in inverse generation. -/
def Allowed (source : List Nat) (step : Int) (j d b : Nat) : Prop :=
  (step = 1 ∧ d = j ∧ b = 2) ∨
  ∃ h ∈ descents source, ∃ c, mark source h = some c ∧ width source h = d ∧
    (c : Int) + step = b

theorem fwd_match (ha : accepts w (.segment a j) v = true)
    (hi : i ∈ descents v) :
    ∃ b, mark v i = some b ∧ Allowed w 1 j (width v i) b := by
  obtain ⟨f,g,hf,hg,he⟩ := stored_edge ha
  obtain ⟨b,hb,hpos,hmem,_⟩ := hg.coords i hi
  refine ⟨b,hb,?_⟩
  rcases he.contents_iff.mp hmem with hold | hnew
  · rw [contents_relabel,List.mem_map] at hold
    obtain ⟨⟨y,d⟩,hy,heq⟩ := hold
    change (y+1,d) = (b,width v i) at heq
    obtain ⟨rfl,he'⟩ := Prod.mk.inj heq
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨h,hh,hm,hd⟩ := hf.onto y d hy
      exact Or.inr ⟨h,hh,y,hm,hd.trans he',by omega⟩
  · exact Or.inl ⟨rfl,hnew.2,hnew.1⟩

theorem inv_match (ha : accepts w (.segment a j) v = true)
    (hi : i ∈ descents w) :
    ∃ b, mark w i = some b ∧ Allowed v (-1) j (width w i) b := by
  obtain ⟨f,g,hf,hg,he⟩ := stored_edge ha
  obtain ⟨b,hb,hpos,hmem,_⟩ := hf.coords i hi
  have hp : (b+1,width w i) ∈ contents g := by
    apply he.contents_iff.mpr
    left
    rw [contents_relabel,List.mem_map]
    exact ⟨(b,width w i),hmem,rfl⟩
  have hu : (b+1,width w i-1+1) ∈ contents g := by rwa [Nat.sub_add_cancel hpos]
  obtain ⟨h,hh,hm,hd⟩ := hg.onto _ _ hu
  exact ⟨b,hb,Or.inr ⟨h,hh,b+1,hm,by omega,by omega⟩⟩

theorem extend_descent (r : List Nat) (hi : i ∈ descents p) :
    i ∈ descents (p ++ r) ∧ width (p ++ r) i = width p i := by
  obtain ⟨h0,hl,hd⟩ := Contrib.descent_iff.mp hi
  have hget (j : Nat) (hj : j < p.length) : (p ++ r).getD j 0 = p.getD j 0 := by
    rw [List.getD,List.getElem?_append_left hj]
    rfl
  have ht : (p ++ r).take i = p.take i := by
    rw [List.take_append_of_le_length (Nat.le_of_lt hl)]
  constructor
  · rw [Contrib.descent_iff,hget i hl,hget (i-1) (by omega),List.length_append]
    omega
  · rw [width,leftBlock,hget i hl,ht]
    rfl

/-- Every prefix descent, not just the last one, passes the width/interval test. -/
def Intervals (trial source : List Nat) (step : Int) (j : Nat) : Prop :=
  ∀ i ∈ descents trial, ∃ low high b,
    mark trial i = some low ∧ (leftBlock trial i).min? = some high ∧
    low ≤ b ∧ b ≤ high ∧ Allowed source step j (width trial i) b

theorem intervals_of_matches {source : List Nat} {step : Int} (nd : (p ++ r).Nodup)
    (hm : ∀ i ∈ descents (p ++ r), ∃ b, mark (p ++ r) i = some b ∧
      Allowed source step j (width (p ++ r) i) b) :
    Intervals p source step j := by
  intro i hi
  obtain ⟨hi',hd⟩ := extend_descent r hi
  obtain ⟨b,hb,hc⟩ := hm i hi'
  obtain ⟨low,c,high,hl,he,hu,hlo,hhi⟩ := Marks.mark_bounds_of_descent nd hi 0
  have h := Option.some.inj (he.symm.trans hb)
  subst c
  exact ⟨low,high,b,hl,hu,hlo,hhi,hd ▸ hc⟩

/-- Placing x after p. The unused list before placement and the remaining list
after placement may be independently permuted. The predicate uses no tree data. -/
structure Passes (p : List Nat) (x : Nat) (unused rest required : List Nat)
    (target : Nat) (source : List Nat) (step : Int) (j : Nat) : Prop where
  forceMin : ∀ m, unused.min? = some m → m ∈ required → x = m
  forceMax : ∀ m, unused.max? = some m → m ∉ required → x = m
  ascent : x ∈ required ↔ Rise p x
  forbidden : ∀ l b s t z, p ++ [x] = l ++ [s,t] ++ b → rest.max? = some z →
    x < s → s < t → z ≤ t
  fixed : ∀ m, rest.min? = some m →
    let count := k (p ++ [x] ++ [m]) - 1
    count + 1 ≤ target ∧ target ≤ count + rest.length
  finalCount : rest = [] → k (p ++ [x]) = target
  intervals : Intervals (p ++ [x]) source step j

theorem passes_of_matches {source unused rest req : List Nat} {target : Nat} {step : Int}
    (hd : admissible (p ++ x :: r) = true)
    (hu : unused.Perm (x :: r)) (hr : rest.Perm r)
    (ht : ∀ z, z ∈ tops (p ++ x :: r) ↔ z ∈ req) (hk : k (p ++ x :: r) = target)
    (hm : ∀ i ∈ descents (p ++ x :: r), ∃ b, mark (p ++ x :: r) i = some b ∧
      Allowed source step j (width (p ++ x :: r) i) b) :
    Passes p x unused rest req target source step j := by
  obtain ⟨hp,hbad⟩ := (admissible_iff _).mp hd
  have hn := hp.nodup_iff.mpr (List.nodup_range' 1)
  obtain ⟨hmin,hmax⟩ := forced hn hu
  have he : p ++ [x] ++ r = p ++ x :: r := by simp
  constructor
  · exact fun m h ha ↦ hmin m h ((ht m).mpr ha)
  · exact fun m h ha ↦ hmax m h (fun h' ↦ ha ((ht m).mp h'))
  · exact (ht x).symm.trans (rise_iff hn)
  · exact fun _ _ _ _ _ e h ↦ third_item hbad hr e (List.max?_eq_some_iff.mp h).1
  · intro m h
    have hf := record_interval (p ++ [x]) hr h
    rw [he,hk] at hf
    exact hf
  · intro hr0
    subst rest
    have hz : r = [] := hr.symm.eq_nil
    subst r
    exact hk
  · apply intervals_of_matches (r := r)
    · rwa [he]
    · rw [he]
      exact hm

/-- Forward filtering is necessary for any completion accepted by the full executable
segment test. All possible orderings of the unused letters are covered. -/
theorem forward_passes {unused rest : List Nat}
    (ha : accepts w (.segment a j) (p ++ x :: r) = true)
    (hu : unused.Perm (x :: r)) (hr : rest.Perm r) :
    Passes p x unused rest ((tops w).map Nat.succ) (k w - j + 1) w 1 j := by
  have ht := ha
  simp only [accepts,Word.legal,Bool.and_eq_true,List.isPerm_iff,beq_iff_eq,
    decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨_,had⟩,hl⟩,_⟩,⟨⟨⟨_,hp⟩,hk⟩,_⟩⟩ := ht
  exact passes_of_matches had hu hr (fun _ ↦ hp.mem_iff) (by omega)
    (fun _ hi ↦ fwd_match ha hi)

/-- Inverse generation tests shifted-down ascent tops and the inverse root count.
The signed comparison makes the new child mark ineligible as a parent coordinate. -/
theorem inverse_passes {unused rest : List Nat}
    (ha : accepts (p ++ x :: r) (.segment a j) v = true)
    (hu : unused.Perm (x :: r)) (hr : rest.Perm r) :
    Passes p x unused rest ((tops v).map Nat.pred) (k v + j - 1) v (-1) j := by
  have ht := ha
  simp only [accepts,Word.legal,Bool.and_eq_true,List.isPerm_iff,beq_iff_eq,
    decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨had,_⟩,_⟩,_⟩,⟨⟨⟨_,hp⟩,hk⟩,_⟩⟩ := ht
  have hp' := hp.map Nat.pred
  rw [List.map_map,show Nat.pred ∘ Nat.succ = id from rfl,List.map_id] at hp'
  exact passes_of_matches had hu hr (fun _ ↦ hp'.symm.mem_iff) (by omega)
    (fun _ hi ↦ inv_match ha hi)

/-- The last-position branch of possible: after a nonempty prefix, failure to
make an ascent is a genuine descent, so the interval test applies. -/
theorem last_descent (hp : p ≠ []) (hd : (p ++ [x]).Nodup) (hn : ¬Rise p x) :
    p.length ∈ descents (p ++ [x]) := by
  let y := p.getLast hp
  have hy : y ∈ p := List.getLast_mem hp
  have hne : y ≠ x := (List.nodup_append.mp hd).2.2 _ hy x (by simp)
  have hge : ¬ y < x := fun h ↦ hn ⟨p.dropLast,y,(List.dropLast_concat_getLast hp).symm,h⟩
  have hh : p = p.dropLast ++ [y] := (List.dropLast_concat_getLast hp).symm
  have hpos := List.length_pos_iff.mpr hp
  have hprev : (p ++ [x]).getD (p.length-1) 0 = y := by
    rw [List.getD,List.getElem?_append_left (by omega),← List.length_dropLast]
    conv => lhs; arg 1; arg 1; rw [hh]
    simp
  rw [Contrib.descent_iff,hprev]
  simp [List.getD]
  omega

theorem prefix_good (ha : admissible (p ++ r) = true) :
    Good ((p ++ r).length+1) p := by
  obtain ⟨hp,hb⟩ := (admissible_iff _).mp ha
  have hg := standard_word hp hb
  refine ⟨(List.nodup_append.mp hg.nd).1,fun y hy ↦ hg.lt y (List.mem_append_left _ hy),?_⟩
  rintro ⟨l,b,c,s,u,y,z,t,he,h⟩
  exact hb ⟨l,b,c,s ++ r,u,y,z,t,by rw [he,List.append_assoc],h⟩

/-- A prefix need not itself use a consecutive alphabet. The least letter of
its actual alphabet is still the tree root, below every descent mark. -/
theorem prefix_mark_ge_two (ha : admissible (p ++ r) = true)
    (hi : i ∈ descents p) {b : Nat} (hm : mark p i = some b) : 2 ≤ b := by
  obtain ⟨tree,h⟩ := exists_psi (prefix_good ha)
  cases tree with
  | node y f =>
    have spec := h.spec
    obtain ⟨a,ha',_,hm',_⟩ := (psi_desc h).coords i hi
    have he := Option.some.inj (ha'.symm.trans hm)
    subst a
    have hx : b ∈ labels f := (mem_labels _ _).mpr ⟨_,hm'⟩
    have hby := ((valid_node_iff _ _).mp spec.valid).1 b hx
    have hy : y ∈ p ++ [(p ++ r).length+1] :=
      spec.perm.mem_iff.mp (by simp [labels_cons])
    rcases List.mem_append.mp hy with hleft|hright
    · have hp := ((admissible_iff _).mp ha).1
      have := List.mem_range'_1.mp (hp.mem_iff.mp (List.mem_append_left r hleft))
      omega
    · have := List.mem_singleton.mp hright
      omega

/-- In inverse generation, using child mark 2 would propose 1 and miss this interval. -/
theorem inverse_two_excluded (ha : admissible (p ++ r) = true)
    (hi : i ∈ descents p) {low : Nat} (hm : mark p i = some low) :
    ¬ ((low : Int) ≤ (2 : Int) + (-1)) := by
  have := prefix_mark_ge_two ha hi hm
  omega

/-- As a set of unused letters, erasing x or filtering it out gives the same
remaining permutation. Sorting merely changes the order of trial. -/
theorem remaining_after {unused : List Nat} (hu : unused.Perm (x :: r))
    (nd : (x :: r).Nodup) :
    (unused.filter fun y ↦ y != x).Perm r ∧ x ∈ ord unused := by
  have hx := (List.nodup_cons.mp nd).1
  have he : (r.filter fun y ↦ y != x) = r := by
    apply List.filter_eq_self.mpr
    intro y hy
    have hne : y ≠ x := fun e ↦ hx (e ▸ hy)
    simp [hne]
  constructor
  · have h := hu.filter (fun y ↦ y != x)
    simpa [he] using h
  · exact (ord_perm unused).mem_iff.mpr (hu.mem_iff.mpr (by simp))

/-- The same letter collections as the two generators. -/
def unusedFrom (letters p : List Nat) := letters.filter fun y ↦ !p.contains y

def parentLetters (v : List Nat) := (v.filter fun y ↦ y != 1).map Nat.pred

def Survives (p : List Nat) (x : Nat) (letters req : List Nat)
    (target : Nat) (source : List Nat) (step : Int) (j : Nat) : Prop :=
  let unused := unusedFrom letters p
  0 < x ∧ x ∈ ord unused ∧
    Passes p x unused (unused.filter fun y ↦ y != x) req target source step j

theorem available {letters : List Nat} (ha : admissible (p ++ x :: r) = true)
    (hp : (p ++ x :: r).Perm letters) :
    0 < x ∧ (unusedFrom letters p).Perm (x :: r) ∧ (x :: r).Nodup := by
  have hq := ((admissible_iff _).mp ha).1
  have nd := hq.nodup_iff.mpr (List.nodup_range' 1)
  have h := List.mem_range'_1.mp (hq.mem_iff.mp (show x ∈ p ++ x :: r by simp))
  have ⟨_,hn,hs⟩ := List.nodup_append.mp nd
  refine ⟨by omega,?_,hn⟩
  have hm := hp.symm.filter (fun y ↦ !p.contains y)
  have hdrop : (p.filter fun y ↦ !p.contains y) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hy]
  have hkeep : ((x :: r).filter fun y ↦ !p.contains y) = x :: r := by
    apply List.filter_eq_self.mpr
    intro y hy
    have hne : y ∉ p := fun h ↦ hs y h y hy rfl
    simp [hne]
  rw [List.filter_append,hdrop,hkeep,List.nil_append] at hm
  exact hm

theorem forward_survives (ha : accepts w (.segment a j) (p ++ x :: r) = true) :
    Survives p x (w.map Nat.succ ++ [1]) ((tops w).map Nat.succ) (k w - j + 1) w 1 j := by
  have ht := ha
  simp only [accepts,Bool.and_eq_true,List.isPerm_iff] at ht
  obtain ⟨⟨⟨⟨_,hd⟩,_⟩,_⟩,⟨⟨⟨hp,_⟩,_⟩,_⟩⟩ := ht
  have he : (p ++ x :: r).Perm (w.map Nat.succ ++ [1]) :=
    hp.trans (List.perm_append_comm (l₁ := [1]) (l₂ := w.map Nat.succ))
  obtain ⟨h0,hu,hn⟩ := available hd he
  obtain ⟨hr,hm⟩ := remaining_after hu hn
  exact ⟨h0,hm,forward_passes ha hu hr⟩

theorem inverse_survives (ha : accepts (p ++ x :: r) (.segment a j) v = true) :
    Survives p x (parentLetters v) ((tops v).map Nat.pred) (k v + j - 1) v (-1) j := by
  have ht := ha
  simp only [accepts,Bool.and_eq_true,List.isPerm_iff] at ht
  obtain ⟨⟨⟨⟨hd,_⟩,_⟩,_⟩,⟨⟨⟨hp,_⟩,_⟩,_⟩⟩ := ht
  have he : (p ++ x :: r).Perm (parentLetters v) := by
    have hq := ((admissible_iff _).mp hd).1
    have hkeep : (((p ++ x :: r).map Nat.succ).filter fun y ↦ y != 1) =
        (p ++ x :: r).map Nat.succ := by
      apply List.filter_eq_self.mpr
      intro y hy
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      have := List.mem_range'_1.mp (hq.mem_iff.mp hb)
      simp
      omega
    have hm := (hp.filter (fun y ↦ y != 1)).map Nat.pred
    rw [List.filter_cons, if_neg (by decide),hkeep,List.map_map,
      show Nat.pred ∘ Nat.succ = id from rfl,List.map_id] at hm
    exact hm.symm
  obtain ⟨h0,hu,hn⟩ := available hd he
  obtain ⟨hr,hm⟩ := remaining_after hu hn
  exact ⟨h0,hm,inverse_passes ha hu hr⟩

end P32.Filters
