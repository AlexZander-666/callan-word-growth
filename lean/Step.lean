import Contrib
import Interface

/-! The position lemma under the exact induction hypotheses at a Psi step.
The correction correspondence and right-hand weight identity are inputs. -/

namespace P32.Position
open Word Forest Bijection Contrib Tree

variable {t m i p : Nat} {u v : List Nat} {f g h : Forest}

theorem get_left (v : List Nat) (hi : i < u.length) :
    (u ++ v).getD i 0 = u.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem get_right (u v : List Nat) (m i : Nat) :
    (u ++ m :: v).getD (u.length+1+i) 0 = v.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [show u.length + 1 + i - u.length = i+1 by omega, List.getD_eq_getElem?_getD]

theorem dL (u v : List Nat) (m : Nat) (hi : i < u.length) :
    i ∈ descents (u ++ m :: v) ↔ i ∈ descents u := by
  rw [descent_iff, descent_iff, get_left _ hi, get_left _ (by omega)]
  simp only [List.length_append, List.length_cons]
  omega

theorem dM (c : Cut u v m) :
    u.length ∈ descents (u ++ m :: v) ↔ u ≠ [] := by
  rw [descent_iff]
  constructor
  · exact fun h ↦ List.length_pos_iff.mp h.1
  · intro h
    have h0 := List.length_pos_iff.mpr h
    have hl : u.length-1 < u.length := by omega
    have he : (u ++ m :: v).getD u.length 0 = m := by simp [List.getD_eq_getElem?_getD]
    rw [he, get_left _ hl]
    exact ⟨h0, by simp, c.left _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl])⟩

theorem dR (c : Cut u v m) (i : Nat) :
    u.length+1+i ∈ descents (u ++ m :: v) ↔ i ∈ descents v := by
  rw [descent_iff, descent_iff, get_right]
  simp only [List.length_append, List.length_cons]
  cases i with
  | zero =>
    have he : (u ++ m :: v).getD u.length 0 = m := by simp [List.getD_eq_getElem?_getD]
    rw [show u.length+1+0-1 = u.length by omega, he]
    by_cases hv : 0 < v.length
    · have hh : m < v.getD 0 0 :=
        c.right _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv])
      omega
    · omega
  | succ i =>
    rw [show u.length+1+(i+1)-1 = u.length+1+i by omega, get_right, Nat.add_sub_cancel]
    omega

theorem descent_split (c : Cut u v m) (i : Nat) :
    i ∈ descents (u ++ m :: v) ↔ i ∈ descents u ∨ (i = u.length ∧ u ≠ []) ∨
      ∃ j ∈ descents v, i = u.length + 1 + j := by
  constructor
  · intro hi
    rcases Nat.lt_trichotomy i u.length with hl | he | hr
    · exact .inl ((dL u v m hl).mp hi)
    · subst i
      exact .inr (.inl ⟨rfl,(dM c).mp hi⟩)
    · have he : i = u.length + 1 + (i-(u.length+1)) := by omega
      exact .inr (.inr ⟨_,(dR c _).mp (he ▸ hi),he⟩)
  · rintro (hi | ⟨rfl, hu⟩ | ⟨j,hj,rfl⟩)
    · exact (dL u v m (descent_iff.mp hi).2.1).mpr hi
    · exact (dM c).mpr hu
    · exact (dR c j).mpr hj

def Origin (u v : List Nat) (p : Nat) (f h g : Forest) (i x : Nat) : Prop :=
  (i ∈ descents u ∧ mark u i = some x ∧ x ∈ labels f) ∨
  (i = u.length ∧ x = p) ∨
  (∃ j b d, i = u.length+1+j ∧ j ∈ descents v ∧ mark v j = some b ∧
     (b,d+1) ∈ contents h ∧ change v b = x ∧ x ∈ labels g)

theorem origin_unique (du : Describes u f) (dv : Describes v h) (mt : Matches v h g)
    (lo : above p f) (sep : ∀ x ∈ p :: labels f, x ∉ labels g)
    {i j x : Nat} (hi : Origin u v p f h g i x) (hj : Origin u v p f h g j x) : i = j := by
  rcases hi with ⟨hi, hmi, hfi⟩ | ⟨hi, hpi⟩ | ⟨a,b,d,hai,ha,hma,hda,hba,hga⟩ <;>
    rcases hj with ⟨hj, hmj, hfj⟩ | ⟨hj, hpj⟩ | ⟨r,s,e,hrj,hr,hmr,her,hsr,hgr⟩
  · exact du.inj _ hi _ hj (hmi.trans hmj.symm)
  · exact False.elim (Nat.ne_of_gt (lo x hfi) hpj)
  · exact False.elim (sep _ (.tail _ hfi) hgr)
  · exact False.elim (Nat.ne_of_gt (lo x hfj) hpi)
  · exact hi.trans hj.symm
  · exact False.elim (sep _ (by simp [hpi]) hgr)
  · exact False.elim (sep _ (.tail _ hfj) hga)
  · exact False.elim (sep _ (by simp [hpj]) hga)
  · have hbs := mt.inj _ _ _ _ hda her (hba.trans hsr.symm)
    subst s
    have har := dv.inj _ ha _ hr (hma.trans hmr.symm)
    rw [hai, hrj, har]

theorem mark_R (c : Cut u v m) (hi : i ∈ descents v) {x : Nat}
    (hx : mark v i = some x) :
    mark (u ++ m :: v) (u.length+1+i) = some (change v x) := by
  rw [mark_right c hi, if_neg (Nat.not_lt_zero _), hx]
  rfl

theorem step_coords (c : Cut u v m) (du : Describes u f) (dv : Describes v h)
    (mt : Matches v h g) (inc : Increasing g)
    (sum : ∀ x, weightSum v x = some (Forest.weight x g))
    (lo : above p f) (sep : ∀ x ∈ p :: labels f, x ∉ labels g)
    (hm : u ≠ [] → u.min? = some p) (len : f.length = k u) (pos : u ≠ [] → 0 < f.length)
    (i : Nat) (hi : i ∈ descents (u ++ m :: v)) :
    ∃ x, mark (u ++ m :: v) i = some x ∧ 0 < width (u ++ m :: v) i ∧
      (x,width (u ++ m :: v) i) ∈ contents (g ++ [node p f]) ∧
      extra (u ++ m :: v) i = some (left x (g ++ [node p f]) : Int) ∧
      Origin u v p f h g i x := by
  rcases (descent_split c i).mp hi with hL | ⟨rfl,hu⟩ | ⟨j,hj,rfl⟩
  · obtain ⟨x, hx, hw, hd, he⟩ := du.coords _ hL
    have mem := (mem_labels _ _).mpr ⟨_,hd⟩
    have lp : left x [node p f] = left x f := by
      simpa using left_promote [] f [] (lo _ mem)
    have ha := sep x (.tail _ mem)
    rw [mark_left c hL, widthL _ _ _ (descent_iff.mp hL).2.1, extra_left c hL hx]
    refine ⟨x,hx,hw,?_,?_,.inl ⟨hL,hx,mem⟩⟩
    · simp [contents_append, contents, hd]
    · rw [left_append_weight _ inc ha, lp, he, sum]
      rfl
  · have lp : left p [node p f] = 0 := by
      simpa using left_insert_min p [] f [] (by simp [labels,contents])
    have hp := hm hu
    rw [mark_cut c hi, MinCut.width_cut _ _ _ c.left, ← len, extra_cut c hu hp]
    refine ⟨p,hp,pos hu,?_,?_,.inr (.inl ⟨rfl,rfl⟩)⟩
    · simp [contents_append, contents]
    · rw [left_append_weight _ inc (sep p (.head _)), lp, sum]
      simp
  · obtain ⟨x,hx,hw,hd,he⟩ := dv.coords _ hj
    have heq : width v j = width v j - 1 + 1 := by omega
    have hmem : (x,width v j - 1 + 1) ∈ contents h := heq ▸ hd
    obtain ⟨hg,hl⟩ := mt.forward x _ hmem
    rw [← heq] at hg
    have hmg := (mem_labels _ _).mpr ⟨_,hg⟩
    rw [widthR c (descent_iff.mp hj).2.1, extra_right c hj]
    refine ⟨change v x,mark_R c hj hx,hw,?_,?_,.inr (.inr ⟨j,x,_,rfl,hj,hx,hmem,rfl,hmg⟩)⟩
    · rw [contents_append]; exact List.mem_append_left _ hg
    · rw [left_append_of_mem _ inc hmg,hl,he]

theorem step_onto (c : Cut u v m) (du : Describes u f) (dv : Describes v h)
    (mt : Matches v h g) (hm : u ≠ [] → u.min? = some p) (len : f.length = k u)
    (x d : Nat) (hx : (x,d+1) ∈ contents (g ++ [node p f])) :
    ∃ i ∈ descents (u ++ m :: v), mark (u ++ m :: v) i = some x ∧
      width (u ++ m :: v) i = d+1 := by
  rw [contents_append] at hx
  rcases List.mem_append.mp hx with hg | hf
  · obtain ⟨z,hz,he⟩ := mt.back x d hg
    obtain ⟨i,hi,hb,hw⟩ := dv.onto _ _ hz
    refine ⟨u.length+1+i,(dR c _).mpr hi,?_,?_⟩
    · rw [mark_R c hi hb, he]
    · rw [widthR c (descent_iff.mp hi).2.1, hw]
  · simp only [contents, List.append_nil, List.mem_cons, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, hd⟩ | hf
    · have hu : u ≠ [] := by
        intro hu
        rw [len, hu, k] at hd
        omega
      have hi := (dM c).mpr hu
      refine ⟨_,hi,?_,?_⟩
      · rw [mark_cut c hi, hm hu]
      · rw [MinCut.width_cut _ _ _ c.left, ← len, hd]
    · obtain ⟨i,hi,hb,hw⟩ := du.onto _ _ hf
      have hil := (descent_iff.mp hi).2.1
      exact ⟨i,(dL u v m hil).mpr hi, (mark_left c hi _).trans hb,
        (widthL _ _ _ hil).trans hw⟩

/-- Assemble the two sides of the position lemma. The right forest g need
only satisfy CSpec, the position correspondence and the weight equation. -/
theorem describes_append {a : Tree} (good : Good t (u ++ [m] ++ v))
    (least : ∀ x ∈ u ++ v, m < x) (sa : BSpec t u a) (sg : CSpec v g)
    (du : Describes u (child a)) (dv : Describes v h) (mt : Matches v h g)
    (sum : ∀ x, weightSum v x = some (Forest.weight x g)) :
    Describes (u ++ [m] ++ v) (g ++ [a]) := by
  have gu := (good.split least).1
  have c : Cut u v m := ⟨by simpa using good.nd,
    fun x hx ↦ least x (List.mem_append_left _ hx),
    fun x hx ↦ least x (List.mem_append_right _ hx)⟩
  cases a with
  | node p f =>
    change Describes u f at du
    have lo := ((valid_node_iff _ _).mp sa.valid).1
    have len : f.length = k u := sa.count
    have sep : ∀ x ∈ p :: labels f, x ∉ labels g := by
      intro x hx hy
      have hv := sg.perm.mem_iff.mp hy
      rw [← labels_node] at hx
      rcases List.mem_append.mp (sa.perm.mem_iff.mp hx) with hu | ht
      · exact (List.nodup_append.mp c.nd).2.2 x hu x (.tail _ hv) rfl
      · obtain rfl := List.mem_singleton.mp ht
        exact Nat.lt_irrefl _ (good.lt x (List.mem_append_right _ hv))
    have hm : u ≠ [] → u.min? = some p := by
      intro hu
      obtain ⟨xs,he,_,_,_⟩ := nonempty_node gu sa hu
      have ps := ord_perm u
      have so := ord_sorted gu.nd
      rw [he] at ps so
      apply List.min?_eq_some_iff.mpr
      refine ⟨ps.mem_iff.mp (.head _), ?_⟩
      intro x hx
      rcases List.mem_cons.mp (ps.mem_iff.mpr hx) with rfl | hxs
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp so).1 _ hxs)
    have pos : u ≠ [] → 0 < f.length := by
      intro hu
      obtain ⟨_,_,_,hne,_⟩ := nonempty_node gu sa hu
      exact List.length_pos_iff.mpr hne
    have all := step_coords c du dv mt sg.valid.inc sum lo sep hm len pos
    rw [List.append_assoc, List.singleton_append]
    constructor
    · intro i hi
      obtain ⟨x,hx,hw,hd,he,_⟩ := all i hi
      exact ⟨x,hx,hw,hd,he⟩
    · exact step_onto c du dv mt hm len
    · intro i hi j hj he
      obtain ⟨x,hx,_,_,_,oxi⟩ := all i hi
      obtain ⟨y,hy,_,_,_,oyj⟩ := all j hj
      have eq := Option.some.inj (hx.symm.trans (he.trans hy))
      subst y
      exact origin_unique du dv mt lo sep oxi oyj

/-- Psi.step with the corrected right forest. No independent CSpec assumption
is required, since turn_spec supplies it from the right BSpec. -/
theorem describes_step {a b : Tree}
    (good : Good t (u ++ [m] ++ v)) (least : ∀ x ∈ u ++ v, m < x)
    (sa : BSpec t u a) (sb : BSpec t v b)
    (du : Describes u (child a)) (dv : Describes v (child b))
    (mt : Matches v (child b) (turn t v b))
    (sum : ∀ x, weightSum v x = some (Forest.weight x (turn t v b))) :
    Describes (u ++ [m] ++ v) (turn t v b ++ [a]) :=
  describes_append good least sa (turn_spec (good.split least).2.1 sb).1 du dv mt sum

theorem describes_empty : Describes [] [] := by
  constructor <;> simp [descents, contents]


end P32.Position
