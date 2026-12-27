import Word
import Forest
import Separation
import Growth
import Relabel

/-!
Conditional last step of the word-rule paper. Non-root labels start at 2 and include the sentinel
n + 1. Relabelling the old forest by Nat.succ also shifts this sentinel.
No hypothesis identifies a segment test with insertion or with a tree operation.
-/
namespace P32.Signature

open Forest Word

/-- The precise coordinate of a descent in the actual alphabet. -/
def Coord (w : List Nat) (f : Forest) (i x : Nat) : Prop :=
  mark w i = some x ∧ 0 < width w i ∧ (x,width w i) ∈ contents f ∧
    extra w i = some (left x f : Int)

/-- Word-side data of (4)–(5) for F on a permutation of 1 through n.
Restricted to nonempty words. Admissibility is checked separately. Only structural and single-word data enter. -/
structure Represents (w : List Nat) (f : Forest) : Prop where
  nonempty : w ≠ []
  valid : Valid f
  alphabet : ∀ x, x ∈ labels f ↔ 2 ≤ x ∧ x ≤ w.length + 1
  leafSet : ∀ x, x ∈ leaves f ↔ x ∈ tops w ∨ x = w.length + 1
  rootCount : f.length = k w
  coords : ∀ i ∈ descents w, ∃ x, Coord w f i x
  onto : ∀ x d, (x,d+1) ∈ contents f → ∃ i ∈ descents w, mark w i = some x ∧ width w i = d+1
  inj : ∀ i ∈ descents w, ∀ r ∈ descents w, mark w i = mark w r → i = r

variable {w v : List Nat} {f g : Forest} {a j : Nat}

theorem Represents.of_mark (h : Represents w f) {i x : Nat}
    (hi : i ∈ descents w) (hx : mark w i = some x) : Coord w f i x := by
  obtain ⟨y,hc⟩ := h.coords i hi
  have he := Option.some.inj (hc.1.symm.trans hx)
  exact he ▸ hc

theorem Represents.shift_above (h : Represents w f) : above 2 (relabel Nat.succ f) := by
  intro x hx
  rw [labels_relabel] at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have := (h.alphabet y).mp hy
  omega

def compareAt (w v : List Nat) (i r : Nat) : Bool :=
  match mark w i, mark v r with
  | some b, some c =>
    b+1 == c && width w i == width v r &&
      match extra v r, extra w i with
      | some u, some t => u - t == 0
      | _, _ => false
  | _, _ => false

theorem consistent_iff :
    consistent w v = true ↔
      ∀ i ∈ descents w, ∃ r ∈ descents v, compareAt w v i r = true := by
  change ((descents w).all fun i ↦ (descents v).any fun r ↦ compareAt w v i r) = true ↔ _
  simp only [List.all_eq_true,List.any_eq_true]

theorem compare_iff {i r x y : Nat} (hw : Coord w f i x) (hv : Coord v g r y) :
    compareAt w v i r = true ↔ x+1 = y ∧ width w i = width v r ∧ left x f = left y g := by
  simp only [compareAt,hw.1,hv.1,hw.2.2.2,hv.2.2.2,Bool.and_eq_true,beq_iff_eq]
  omega

def hits (v : List Nat) :=
  (descents v).filter (fun i ↦ mark v i == some 2)

def decode (v : List Nat) (s : List Nat) : Option Word.Key :=
  ((do
    guard (2 ≤ v.length)
    match s with
    | [i] =>
      let l ← extra v i
      guard (0 ≤ l)
      return (1 + l.toNat, width v i)
    | _ => none) : Option (Nat × Nat)).map fun (a,j) ↦ .segment a j

theorem read_unfold (v : List Nat) :
    readKey v = if v = [1] ∨ (tops v).contains 2 then some .E else decode v (hits v) := rfl

theorem hit_mem (i : Nat) :
    i ∈ hits v ↔ i ∈ descents v ∧ mark v i = some 2 := by
  simp [hits]

theorem read_hit (hv : Represents v g) (hr : readKey v = some (.segment a j)) :
    (2,j) ∈ contents g ∧ left 2 g = a-1 := by
  rw [read_unfold] at hr
  split at hr
  · cases hr
  · cases he : hits v with
    | nil => simp [he,decode] at hr
    | cons i is =>
      cases is with
      | cons z zs => simp [he,decode] at hr
      | nil =>
        obtain ⟨hi,hx⟩ := (hit_mem (v := v) i).mp (by simp [he])
        obtain ⟨_,_,hdeg,hex⟩ := hv.of_mark hi hx
        by_cases hlen : 2 ≤ v.length
        · simp [he,decode,hlen,hex] at hr
          obtain ⟨rfl,rfl⟩ := hr
          exact ⟨hdeg,by omega⟩
        · obtain ⟨hmem,_⟩ := List.mem_filter.mp hi
          obtain ⟨k,hk,_⟩ := List.mem_range'.mp hmem
          omega

theorem accepts_iff :
    accepts w (.segment a j) v = true ↔
      (((admissible w = true ∧ admissible v = true) ∧
        (1 ≤ j ∧ j ≤ k w ∧ 1 ≤ a ∧ a+j ≤ k w+1)) ∧
        readKey v = some (.segment a j)) ∧
      (((v.Perm (1 :: w.map Nat.succ) ∧ (tops v).Perm ((tops w).map Nat.succ)) ∧
        k v + j = k w + 1) ∧ consistent w v = true) := by
  simp only [accepts,Word.legal,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff,beq_iff_eq]

theorem shifted_contents (x d : Nat) :
    (x,d) ∈ contents (relabel Nat.succ f) ↔ ∃ y, (y,d) ∈ contents f ∧ y+1 = x := by
  rw [contents_relabel,List.mem_map]
  constructor
  · rintro ⟨⟨y,k⟩,hk,h⟩
    change (y+1,k) = (x,d) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨y,hk,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(y,d),hy,rfl⟩

theorem match_old (hw : Represents w f) (hv : Represents v g)
    (hm : consistent w v = true) {x d : Nat} (hx : (x,d+1) ∈ contents f) :
    (x+1,d+1) ∈ contents g ∧ left x f = left (x+1) g := by
  obtain ⟨i,hi,hix,hid⟩ := hw.onto x d hx
  obtain ⟨r,hr,hcmp⟩ := consistent_iff.mp hm i hi
  obtain ⟨y,hry⟩ := hv.coords r hr
  obtain ⟨rfl,he,hl⟩ := (compare_iff (hw.of_mark hi hix) hry).mp hcmp
  exact ⟨by rw [← hid,he]; exact hry.2.2.1,hl⟩

theorem accepts_grow (hw : Represents w f) (hv : Represents v g)
    (hac : accepts w (.segment a j) v = true) :
    g = grow 2 (.block a j) (relabel Nat.succ f) := by
  obtain ⟨⟨⟨_,hleg⟩,hr⟩,⟨⟨⟨hp,ht⟩,_⟩,hm⟩⟩ := accepts_iff.mp hac
  have hl : v.length = w.length + 1 := by simpa using hp.length_eq
  have hk : (Forest.Key.block a j).legal (relabel Nat.succ f).length := by
    rw [relabel_length,hw.rootCount,Forest.Key.legal]
    omega
  have edge := grow_insertion 2 hk
  have hab := hw.shift_above
  symm
  apply separation_by_labels (edge.valid (valid_relabel hw.valid (strict_succ f)) hab) hv.valid
  · intro x
    rw [mem_labels,hv.alphabet]
    constructor
    · rintro ⟨d,hd⟩
      rcases edge.contents_iff.mp hd with hs | h2
      · obtain ⟨y,hy,rfl⟩ := (shifted_contents _ _).mp hs
        have := (hw.alphabet y).mp ((mem_labels y f).mpr ⟨d,hy⟩)
        omega
      · omega
    · rintro ⟨hlo,hhi⟩
      by_cases hx : x = 2
      · exact ⟨j,edge.contents_iff.mpr (Or.inr ⟨hx,rfl⟩)⟩
      · have hy := (hw.alphabet (x-1)).mpr (by omega)
        obtain ⟨d,hd⟩ := (mem_labels _ _).mp hy
        exact ⟨d,edge.contents_iff.mpr (Or.inl ((shifted_contents _ _).mpr ⟨x-1,hd,by omega⟩))⟩
  · intro x
    have hle : leaves (grow 2 (.block a j) (relabel Nat.succ f)) =
        (leaves f).map Nat.succ := by simpa [leaves_relabel] using edge.leaves_eq
    rw [hle,hv.leafSet,ht.mem_iff,List.mem_map,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rcases (hw.leafSet y).mp hy with h | h
      · exact Or.inl ⟨y,h,rfl⟩
      · exact Or.inr (by omega)
    · rintro (⟨y,hy,rfl⟩ | rfl)
      · exact ⟨y,(hw.leafSet y).mpr (Or.inl hy),rfl⟩
      · exact ⟨w.length+1,(hw.leafSet _).mpr (Or.inr rfl),by omega⟩
  · intro x d hd
    rcases edge.contents_iff.mp hd with hs | h2
    · obtain ⟨y,hy,rfl⟩ := (shifted_contents _ _).mp hs
      have hym := (mem_labels y f).mpr ⟨d+1,hy⟩
      have hyl := (hw.alphabet y).mp hym
      obtain ⟨hdeg,hleft⟩ := match_old hw hv hm hy
      exact ⟨hdeg,(edge.old_left (by omega)).trans
        ((left_relabel (strict_succ f) hym).trans hleft)⟩
    · obtain ⟨rfl,he⟩ := h2
      change d+1 = j at he
      rw [he]
      obtain ⟨hdeg,hleft⟩ := read_hit hv hr
      exact ⟨hdeg,(edge.new_slot hab).1.trans hleft.symm⟩

theorem filter_singleton {l : List Nat} {i : Nat} (hn : l.Nodup) (hi : i ∈ l)
    (hu : ∀ r ∈ l, i = r) : l = [i] := by
  cases l with
  | nil => cases hi
  | cons a tail =>
    have he := hu a (by simp)
    subst a
    cases tail with
    | nil => rfl
    | cons b bs =>
      have h := hu b (by simp)
      exact ((List.nodup_cons.mp hn).1 (by simp [h])).elim

theorem read_of_hit (hv : Represents v g) (h2 : (2,j) ∈ contents g)
    (ha : 1 ≤ a) (hj : 1 ≤ j) (hl : left 2 g = a-1)
    (hlen : 2 ≤ v.length) (hnt : 2 ∉ tops v) : readKey v = some (.segment a j) := by
  cases j with
  | zero => omega
  | succ d =>
    obtain ⟨i,hi,hm,hd⟩ := hv.onto 2 d h2
    have hnd : (hits v).Nodup :=
      (List.nodup_range' 1).sublist (List.filter_sublist.trans List.filter_sublist)
    have he : hits v = [i] := by
      apply filter_singleton hnd ((hit_mem i).mpr ⟨hi,hm⟩)
      intro r hr
      obtain ⟨hr,hxr⟩ := (hit_mem r).mp hr
      exact hv.inj i hi r hr (hm.trans hxr.symm)
    have hne : v ≠ [1] := by
      intro heq
      simp [heq] at hlen
    have hex := (hv.of_mark hi hm).2.2.2
    rw [read_unfold]
    simp [hne,hnt,decode,he,hlen,hex,hd,hl]
    rw [show 1 + (a - 1) = a by omega]
    rfl

theorem tops_step (x y : Nat) (xs : List Nat) :
    tops (x :: y :: xs) = if x < y then y :: tops (y :: xs) else tops (y :: xs) := by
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

theorem tops_sub (a : Nat) (xs : List Nat) :
    (tops (a :: xs)).Sublist xs := by
  induction xs generalizing a with
  | nil => exact .slnil
  | cons y ys ih =>
    rw [tops_step]
    split
    · exact (ih y).cons_cons y
    · exact (ih y).cons y

theorem top_data (ha : admissible w = true) :
    (tops w).Nodup ∧ ∀ x ∈ tops w, 1 ≤ x ∧ x ≤ w.length := by
  have hp := ((admissible_iff w).mp ha).1
  have hs : (tops w).Sublist w := by
    cases w with
    | nil => exact .slnil
    | cons a xs => exact (tops_sub a xs).cons a
  refine ⟨(hp.nodup_iff.mpr (List.nodup_range' 1)).sublist hs,?_⟩
  intro x hx
  obtain ⟨i,hi,he⟩ := List.mem_range'.mp (hp.mem_iff.mp (hs.subset hx))
  rw [Nat.one_mul] at he
  omega

theorem tops_perm (hw : Represents w f) (hv : Represents v g)
    (ha : admissible w = true) (hb : admissible v = true) (hlen : v.length = w.length+1)
    (he : leaves g = (leaves f).map Nat.succ) :
    (tops v).Perm ((tops w).map Nat.succ) := by
  obtain ⟨hnw,htw⟩ := top_data ha
  obtain ⟨hnv,htv⟩ := top_data hb
  have hn : ((tops w).map Nat.succ).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact hnw.imp (fun h e ↦ h (Nat.succ.inj e))
  apply (List.perm_ext_iff_of_nodup hnv hn).mpr
  intro x
  rw [List.mem_map]
  constructor
  · intro hx
    have hm := (hv.leafSet x).mpr (Or.inl hx)
    rw [he,List.mem_map] at hm
    obtain ⟨y,hy,rfl⟩ := hm
    refine ⟨y,?_,rfl⟩
    have := htv _ hx
    exact ((hw.leafSet y).mp hy).resolve_right (by omega)
  · rintro ⟨y,hy,rfl⟩
    have hmem : y.succ ∈ leaves g := by
      rw [he,List.mem_map]
      exact ⟨y,(hw.leafSet y).mpr (Or.inl hy),rfl⟩
    have := htw _ hy
    exact ((hv.leafSet _).mp hmem).resolve_right (by omega)

theorem perm_next (ha : admissible w = true) (hb : admissible v = true)
    (hlen : v.length = w.length+1) : v.Perm (1 :: w.map Nat.succ) := by
  have hp := ((admissible_iff v).mp hb).1
  have hq := ((admissible_iff w).mp ha).1
  rw [hlen,List.range'_succ,List.range'_succ_left] at hp
  exact hp.trans ((hq.symm.map Nat.succ).cons 1)

theorem length_next (hw : Represents w f) (hv : Represents v g)
    (edge : Insertion 2 (.block a j) (relabel Nat.succ f) g) :
    v.length = w.length + 1 := by
  have hpos := List.length_pos_iff.mpr hw.nonempty
  have hsent := (hw.alphabet (w.length+1)).mpr (by omega)
  obtain ⟨d,hd⟩ := (mem_labels _ f).mp hsent
  have hmem : (w.length+2,d) ∈ contents g :=
    edge.contents_iff.mpr (Or.inl ((shifted_contents _ _).mpr ⟨w.length+1,hd,rfl⟩))
  have hlo := (hv.alphabet _).mp ((mem_labels _ _).mpr ⟨d,hmem⟩)
  have htop := (hv.alphabet (v.length+1)).mpr (by omega)
  obtain ⟨e,he⟩ := (mem_labels _ _).mp htop
  rcases edge.contents_iff.mp he with hs | he
  · obtain ⟨y,hy,h⟩ := (shifted_contents _ _).mp hs
    have := (hw.alphabet y).mp ((mem_labels _ _).mpr ⟨e,hy⟩)
    omega
  · omega

theorem insertion_consistent (hw : Represents w f) (hv : Represents v g)
    (edge : Insertion 2 (.block a j) (relabel Nat.succ f) g) :
    consistent w v = true := by
  apply consistent_iff.mpr
  intro i hi
  obtain ⟨x,hx⟩ := hw.coords i hi
  have hdeg := hx.2.2.1
  have hlabel := (mem_labels _ _).mpr ⟨_,hdeg⟩
  have hpos := (hw.alphabet x).mp hlabel
  have hlg : left (x+1) g = left x f :=
    (edge.old_left (by omega)).trans (left_relabel (strict_succ f) hlabel)
  have hpair : (x+1,width w i) ∈ contents g :=
    edge.contents_iff.mpr (Or.inl ((shifted_contents _ _).mpr ⟨x,hdeg,rfl⟩))
  have hwidth := hx.2.1
  have hh : (x+1,width w i - 1 + 1) ∈ contents g := by
    rwa [Nat.sub_add_cancel hwidth]
  obtain ⟨r,hr,hm,he⟩ := hv.onto _ _ hh
  refine ⟨r,hr,(compare_iff hx (hv.of_mark hr hm)).mpr ⟨rfl,?_,hlg.symm⟩⟩
  omega

theorem insertion_accepts (hw : Represents w f) (hv : Represents v g)
    (had : admissible w = true) (hbd : admissible v = true)
    (edge : Insertion 2 (.block a j) (relabel Nat.succ f) g) :
    accepts w (.segment a j) v = true := by
  have hleg := edge.spec.1
  rw [relabel_length,hw.rootCount,Forest.Key.legal] at hleg
  have hpos := List.length_pos_iff.mpr hw.nonempty
  have hlen := length_next hw hv edge
  have hle : leaves g = (leaves f).map Nat.succ := by
    simpa [leaves_relabel] using edge.leaves_eq
  have ht := tops_perm hw hv had hbd hlen hle
  have hnt : 2 ∉ tops v := by
    intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp (ht.mem_iff.mp h)
    have hm := (mem_leaves y f).mp ((hw.leafSet y).mpr (Or.inl hy))
    have := (hw.alphabet _).mp ((mem_labels _ _).mpr ⟨0,hm⟩)
    omega
  obtain ⟨hl,_,hc,_⟩ := edge.new_slot hw.shift_above
  rw [Forest.Key.width,relabel_length,hw.rootCount,hv.rootCount] at hc
  have hpair : (2,j) ∈ contents g := edge.contents_iff.mpr (Or.inr ⟨rfl,rfl⟩)
  have hr := read_of_hit hv hpair hleg.1 hleg.2.1 hl (by omega) hnt
  exact accepts_iff.mpr ⟨⟨⟨⟨had,hbd⟩,by omega⟩,hr⟩,
    ⟨⟨⟨perm_next had hbd hlen,ht⟩,hc⟩,insertion_consistent hw hv edge⟩⟩

/-- Exact executable segment criterion under the two independent representations. -/
theorem accepts_iff_grow (hw : Represents w f) (hv : Represents v g)
    (had : admissible w = true) (hbd : admissible v = true) :
    accepts w (.segment a j) v = true ↔
      (Forest.Key.block a j).legal f.length ∧
      g = grow 2 (.block a j) (relabel Nat.succ f) := by
  constructor
  · intro h
    have hleg := (accepts_iff.mp h).1.1.2
    refine ⟨?_,accepts_grow hw hv h⟩
    rw [hw.rootCount,Forest.Key.legal]
    omega
  · rintro ⟨hk,rfl⟩
    exact insertion_accepts hw hv had hbd
      (grow_insertion 2 (by rw [relabel_length]; exact hk))

/-- No second forest can represent the same word. This does not assume the existence
of a representation, nor does it assert that every forest has a word. -/
theorem Represents.unique (hf : Represents w f) (hg : Represents w g) : f = g := by
  apply separation_by_labels hf.valid hg.valid
  · exact fun x ↦ (hf.alphabet x).trans (hg.alphabet x).symm
  · exact fun x ↦ (hf.leafSet x).trans (hg.leafSet x).symm
  intro x d h
  obtain ⟨i,hi,hx,hd⟩ := hf.onto x d h
  have cf := hf.of_mark hi hx
  have cg := hg.of_mark hi hx
  have he := Option.some.inj (cf.2.2.2.symm.trans cg.2.2.2)
  exact ⟨by rw [← hd]; exact cg.2.2.1,by omega⟩

/-- Once an accepted child has a representation, contraction returns the shifted parent
and the same key. The shift includes the sentinel. -/
theorem accepts_recover (hw : Represents w f) (hv : Represents v g)
    (hac : accepts w (.segment a j) v = true) :
    recover 2 g = (relabel Nat.succ f, .block a j) := by
  have h := (accepts_iff.mp hac).1.1
  obtain ⟨hk,he⟩ := (accepts_iff_grow hw hv h.1.1 h.1.2).mp hac
  rw [he]
  exact (grow_insertion 2 (by rw [relabel_length]; exact hk)).recover_eq hw.shift_above

theorem accepts_recover_parent (hw : Represents w f) (hv : Represents v g)
    (hac : accepts w (.segment a j) v = true) :
    (relabel Nat.pred (recover 2 g).1, (recover 2 g).2) = (f, .block a j) := by
  rw [accepts_recover hw hv hac]
  simp only [Prod.mk.injEq, and_true]
  exact relabel_inverse_on (fun _ _ ↦ rfl)

theorem no_segment_empty (v : List Nat) (a j : Nat) :
    accepts [] (.segment a j) v = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hl := (accepts_iff.mp h).1.1.2
  simp [k] at hl
  omega

theorem singleton_rep : Represents [1] [.node 2 []] where
  nonempty := by simp
  valid := by
    constructor
    · simp [Increasing,contents]
    · simp [labels,contents]
    · simp [leaves,contents]
  alphabet := by
    intro x
    simp [labels,contents]
    omega
  leafSet := by
    intro x
    simp [leaves,contents,show tops [1] = [] by decide]
  rootCount := by decide
  coords := by simp [descents]
  onto := by simp [contents]
  inj := by simp [descents]

theorem pair_rep : Represents [2,1] [.node 2 [.node 3 []]] where
  nonempty := by simp
  valid := by
    constructor
    · simp [Increasing,contents]
    · simp [labels,contents]
    · simp [leaves,contents]
  alphabet := by
    intro x
    simp [labels,contents]
    omega
  leafSet := by
    intro x
    simp [leaves,contents,show tops [2,1] = [] by decide]
  rootCount := by decide
  coords := by
    intro i hi
    change i ∈ [1] at hi
    obtain rfl := List.mem_singleton.mp hi
    refine ⟨2,?_⟩
    simp [Coord,contents,show mark [2,1] 1 = some 2 by decide,
      show width [2,1] 1 = 1 by decide,show extra [2,1] 1 = some 0 by decide,
      left,roots,atLabel,cut]
  onto := by
    intro x d hd
    simp [contents] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact ⟨1,by decide,by decide⟩
  inj := by
    intro i hi r hr _
    change i ∈ [1] at hi
    change r ∈ [1] at hr
    exact (List.mem_singleton.mp hi).trans (List.mem_singleton.mp hr).symm

theorem first_segment : accepts [1] (.segment 1 1) [2,1] = true :=
  (accepts_iff_grow singleton_rep pair_rep (by decide) (by decide)).mpr
    ⟨by simp [Forest.Key.legal],by simp [grow,relabel]⟩

end P32.Signature
