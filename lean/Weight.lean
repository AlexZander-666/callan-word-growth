import Interface
import Contrib

/-!
The corrected forest's contents, read once in word order. Each leaf contributes
one and each internal point contributes one minus its outdegree above the cutoff.
The word order need only be a permutation of preorder.
-/
namespace P32.Position

open Forest Word Bijection

variable {w : List Nat} {f g : Forest} {i r : Nat}

abbrev LeafAt (w : List Nat) (i : Nat) :=
  i = 0 ∨ w.getD (i-1) 0 < w.getD i 0

/-- Position i provides its label and degree in the corrected forest. -/
def weightPair (w : List Nat) (i : Nat) : Nat × Nat :=
  if i = 0 ∨ w.getD (i-1) 0 < w.getD i 0 then (w.getD i 0,0)
  else (change w ((mark w i).getD 0),width w i)

theorem letter_eq (hi : i < w.length) : w.getD i 0 = w[i] := by
  simp [List.getD,List.getElem?_eq_getElem hi]

theorem letter_inj (nd : w.Nodup) (hi : i < w.length) (hr : r < w.length)
    (he : w.getD i 0 = w.getD r 0) : i = r := by
  rw [letter_eq hi,letter_eq hr] at he
  exact (List.getElem_inj nd).mp he

theorem not_leaf_desc (nd : w.Nodup) (hi : i < w.length) (hl : ¬LeafAt w i) :
    i ∈ descents w := by
  unfold LeafAt at hl
  have hp : i - 1 < w.length := by omega
  have hn : w.getD i 0 ≠ w.getD (i-1) 0 := fun he ↦ by
    have := letter_inj nd hi hp he
    omega
  rw [Contrib.descent_iff]
  omega

theorem leaf_mem (hi : i < w.length) (hl : LeafAt w i) (hc : CSpec w g) :
    (w.getD i 0,0) ∈ contents g := by
  rw [← mem_leaves,hc.leaf]
  rcases hl with rfl | hrise
  · left
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi,letter_eq hi]
  · right
    have hpos : i ≠ 0 := by
      intro h
      subst i
      exact Nat.lt_irrefl _ hrise
    have hp : i - 1 < w.length := by omega
    refine ⟨w.take (i-1),w.drop (i+1),w.getD (i-1) 0,?_,hrise⟩
    rw [letter_eq hi,letter_eq hp]
    rw [show [w[i-1],w[i]] = [w[i-1]] ++ [w[i]] by rfl,← List.append_assoc,
      ← List.take_succ_eq_append_getElem hp,show i-1+1 = i by omega,
      ← List.take_succ_eq_append_getElem hi,List.take_append_drop]

theorem internal_data (hd : Describes w f) (hi : i ∈ descents w) :
    ∃ d, width w i = d+1 ∧ mark w i = some ((mark w i).getD 0) ∧
      ((mark w i).getD 0,d+1) ∈ contents f := by
  obtain ⟨x,hx,hp,hm,_⟩ := hd.coords i hi
  refine ⟨width w i - 1,by omega,?_⟩
  rw [hx,Nat.sub_add_cancel hp]
  exact ⟨rfl,hm⟩

theorem pair_mem (nd : w.Nodup) (hc : CSpec w g)
    (hd : Describes w f) (hm : Matches w f g) (hi : i < w.length) :
    weightPair w i ∈ contents g := by
  unfold weightPair
  split
  · next hl => exact leaf_mem hi hl hc
  · next hl =>
    obtain ⟨d,hw,_,hp⟩ := internal_data hd (not_leaf_desc nd hi hl)
    rw [hw]
    exact (hm.forward _ _ hp).1

theorem pair_inj (nd : w.Nodup) (hd : Describes w f) (hm : Matches w f g)
    (hi : i < w.length) (hr : r < w.length) (he : weightPair w i = weightPair w r) : i = r := by
  unfold weightPair at he
  split at he
  · split at he
    · exact letter_inj nd hi hr (Prod.mk.inj he).1
    · next hnr =>
      obtain ⟨d,hw,_⟩ := internal_data hd (not_leaf_desc nd hr hnr)
      have := (Prod.mk.inj he).2
      omega
  · next hni =>
    have hdi := not_leaf_desc nd hi hni
    obtain ⟨d,hwi,hmi,hpi⟩ := internal_data hd hdi
    split at he
    · have := (Prod.mk.inj he).2
      omega
    · next hnr =>
      have hdr := not_leaf_desc nd hr hnr
      obtain ⟨e,hwr,hmr,hpr⟩ := internal_data hd hdr
      have hx := hm.inj _ _ _ _ hpi hpr (Prod.mk.inj he).1
      exact hd.inj i hdi r hdr (hmi.trans ((congrArg some hx).trans hmr.symm))

/-- Distinct positions give distinct pairs. The length of the alphabet now ensures
exhaustion, so a second separate argument for the inverse cases is unnecessary. -/
theorem weightPair_perm (nd : w.Nodup) (hc : CSpec w g)
    (hd : Describes w f) (hm : Matches w f g) :
    ((List.range w.length).map (weightPair w)).Perm (contents g) := by
  let ps := (List.range w.length).map (weightPair w)
  have hn : ps.Nodup := by
    unfold ps
    rw [List.Nodup,List.pairwise_map]
    exact List.nodup_range.imp_of_mem fun hi hr hne he ↦ hne
      (pair_inj nd hd hm (List.mem_range.mp hi) (List.mem_range.mp hr) he)
  have ht : (contents g).Nodup :=
    List.Pairwise.of_map Prod.fst (fun _ _ h e ↦ h (congrArg Prod.fst e)) hc.valid.distinct
  have hs : ps ⊆ contents g := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact pair_mem nd hc hd hm (List.mem_range.mp hj)
  have he : (contents g).length = ps.length := by
    simpa [labels,ps] using hc.perm.length_eq
  apply (List.perm_ext_iff_of_nodup hn ht).mpr
  intro p
  refine ⟨fun h ↦ hs h,?_⟩
  intro hp
  by_cases h : p ∈ ps
  · exact h
  · have hnd : (p :: ps).Nodup := List.nodup_cons.mpr ⟨h,hn⟩
    have hl := hnd.length_le_of_subset (l₂ := contents g) (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hh
      · exact hp
      · exact hs hh)
    rw [List.length_cons] at hl
    omega

def price (z : Nat) (p : Nat × Nat) : Int :=
  if z < p.1 then 1 - (p.2 : Int) else 0

theorem weight_price (nd : w.Nodup) (hd : Describes w f) (hi : i < w.length)
    (z : Nat) : Contrib.weight w z i = some (price z (weightPair w i)) := by
  unfold weightPair
  split
  · next hl =>
    rw [Contrib.weight_leaf _ _ _ hl]
    simp [price]
  · next hl =>
    have hi' := not_leaf_desc nd hi hl
    obtain ⟨_,_,he,_⟩ := internal_data hd hi'
    rw [Contrib.weight_internal _ _ _ _ hi' he]
    rfl

theorem sum_prices (nd : w.Nodup) (hd : Describes w f)
    (z : Nat) (is : List Nat) (hi : ∀ i ∈ is, i < w.length) :
    Contrib.total (Contrib.weight w z) is =
      some (((is.map (weightPair w)).map (price z)).sum) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [Contrib.total,weight_price nd hd (hi i (by simp)),
      ih (fun j hj ↦ hi j (List.mem_cons_of_mem _ hj)),
      List.map_cons,List.map_cons,List.sum_cons]
    rfl

theorem perm_sum {l r : List Int} (hp : l.Perm r) : l.sum = r.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem sum_filter (z : Nat) (l : List (Nat × Nat)) :
    (l.map (price z)).sum =
      balance (l.filter fun p ↦ decide (z < p.1)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases h : z < p.1
    · simp [price,h,balance]
    · simp [price,h]

/-- General weight identity. No positivity, permutation alphabet, tree construction,
or bound on the threshold is needed. -/
theorem weightSum_forest (nd : w.Nodup) (hc : CSpec w g)
    (hd : Describes w f) (hm : Matches w f g) (z : Nat) :
    Contrib.weightSum w z = some (Forest.weight z g) := by
  rw [Contrib.weightSum,sum_prices nd hd _ _ (fun _ h ↦ List.mem_range.mp h),
    perm_sum ((weightPair_perm nd hc hd hm).map (price z)),sum_filter]
  rfl

/-- Specialization to the actual corrected forest. The structural BSpec premise
is unused because the single-word coordinate hypotheses suffice. -/
theorem weightSum_turn {t : Nat} {b : Tree} (hw : Good t w) (_hb : BSpec t w b)
    (hc : CSpec w (turn t w b)) (hd : Describes w (child b))
    (hm : Matches w (child b) (turn t w b)) (z : Nat) :
    Contrib.weightSum w z = some (Forest.weight z (turn t w b)) :=
  weightSum_forest hw.nd hc hd hm z

/-- Equivalent root count at the strict cutoff, using the static forest lemma. -/
theorem weightSum_cut (nd : w.Nodup) (hc : CSpec w g)
    (hd : Describes w f) (hm : Matches w f g) (z : Nat) :
    Contrib.weightSum w z = some ((Forest.cut z g).length : Int) := by
  rw [weightSum_forest nd hc hd hm,Forest.cut_length_eq_weight z g hc.valid.inc]

end P32.Position
