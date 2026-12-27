import Interface

namespace P32.Position
open Forest Word Bijection Correction MinCut Tree

theorem internal_iff {f : Forest} {xs : List Nat} (vf : Valid f)
    (pf : (labels f).Perm xs) (x : Nat) :
    x ∈ internal xs f ↔ ∃ d, (x,d+1) ∈ contents f := by
  simp only [internal,List.mem_filter]
  simp
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨d,hx⟩ := (mem_labels x f).mp (pf.mem_iff.mpr h)
    cases d with
    | zero => exact (hn ((mem_leaves _ _).mpr hx)).elim
    | succ d => exact ⟨d,hx⟩
  · rintro ⟨d,hd⟩
    refine ⟨pf.mem_iff.mp ((mem_labels _ _).mpr ⟨_,hd⟩),?_⟩
    intro hl
    have e := look vf.distinct ((mem_leaves _ _).mp hl)
    rw [look vf.distinct hd] at e
    simp at e

theorem raw_matches {w xs ys : List Nat} {f g : Forest}
    (vf : Valid f) (vg : Valid g) (pf : (labels f).Perm xs) (pg : (labels g).Perm ys)
    (align : (internal xs f).map (change w) = internal ys g)
    (nd : (internal ys g).Nodup)
    (eq : (internal ys g).map (coords g) = (internal xs f).map (coords f)) :
    Matches w f g := by
  rw [← align,List.map_map] at eq
  have go (x d : Nat) (hd : (x,d+1) ∈ contents f) :
      (change w x,d+1) ∈ contents g ∧ left (change w x) g = left x f := by
    have hx := (internal_iff vf pf x).mpr ⟨d,hd⟩
    have hy := List.mem_map_of_mem (f:=change w) hx
    rw [align] at hy
    obtain ⟨j,hj⟩ := (internal_iff vg pg _).mp hy
    have hc := List.map_inj_left.mp eq x hx
    simp only [Function.comp_apply,coords_mem vf hd,coords_mem vg hj,Prod.mk.injEq] at hc
    exact ⟨hc.1 ▸ hj,hc.2⟩
  refine ⟨go,?_,?_⟩
  · intro y d hd
    have hy := (internal_iff vg pg y).mpr ⟨d,hd⟩
    rw [← align] at hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨j,hj⟩ := (internal_iff vf pf _).mp hx
    have hl := look vg.distinct (go _ _ hj).1
    rw [look vg.distinct hd] at hl
    obtain rfl := Nat.succ.inj (Option.some.inj hl)
    exact ⟨x,hj,rfl⟩
  · intro x d y j hx hy same
    rw [← align] at nd
    have xx := (internal_iff vf pf x).mpr ⟨d,hx⟩
    have yy := (internal_iff vf pf y).mpr ⟨j,hy⟩
    generalize internal xs f = l at xx yy nd
    revert nd xx yy
    induction l with
    | nil => simp
    | cons a l ih =>
      intro xx yy nd
      rw [List.map_cons,List.nodup_cons] at nd
      rcases List.mem_cons.mp xx with rfl|h <;> rcases List.mem_cons.mp yy with rfl|k
      · rfl
      · exact (nd.1 (List.mem_map.mpr ⟨_,k,same.symm⟩)).elim
      · exact (nd.1 (List.mem_map.mpr ⟨_,h,same⟩)).elim
      · exact ih h k nd.2

theorem turn_matches {w : List Nat} {t : Nat} {b : Tree} (v : Good t w) (h : BSpec t w b) :
    Matches w (child b) (turn t w b) := by
  by_cases ne : w = []
  · subst w
    cases b with
    | node p f =>
      have eq := h.perm
      rw [labels_node] at eq
      have ee := eq.length_eq
      simp at ee
      cases f with
      | cons z u => cases z; simp [labels_cons] at ee
      | nil =>
        have eo : ord [] = [] := (ord_perm []).eq_nil
        rw [turn,eo,src,child]
        have ht : transport [] [] [] = [] := rfl
        rw [ht]
        constructor <;> simp [contents]
  cases b with
  | node m f =>
    obtain ⟨xs,ordEq,pf,nf,hd⟩ := nonempty_node v h ne
    have vf := ((valid_node_iff _ _).mp h.valid).2
    have s := v.sorted
    rw [ordEq,List.cons_append] at s
    have sx := (List.pairwise_cons.mp s).2
    have s1 : ((m::xs) ++ [t]).Pairwise (· < ·) := s
    have sy := (List.pairwise_append.mp s1).1
    have eq : (xs ++ [t]).length = (m::xs).length := by simp
    obtain ⟨_,vg,pg,_,_⟩ := transport_spec sx sy eq vf pf
    have leaf (z : Nat) : z ∈ leaves f ↔ z = t ∨ Top w z := by
      have hz := h.leaf z
      simpa [leaves_cons,nf,show leaves [] = [] by simp [leaves,contents]] using hz
    have ht := (leaf t).mpr (.inl rfl)
    rw [turn,ordEq,src,child]
    refine raw_matches vf vg pf pg ?_ ((internal_sorted sy).imp fun h => Nat.ne_of_lt h)
      (transport_coords sx sy eq vf pf)
    let ns := internal (xs ++ [t]) f
    have hp : w.getD 0 0 = (rightParent f).getD m := by
      cases w with
      | nil => contradiction
      | cons p r => exact Option.some.inj hd
    have sorted : (m::ns).Pairwise (· < ·) :=
      List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp s).1 y (List.mem_filter.mp hy).1,
        internal_sorted sx⟩
    have alphabet := ord_perm w
    rw [ordEq] at alphabet
    have minNotTop : ¬ Top w m := by
      rintro ⟨l,r,x,ew,lt⟩
      have mem := alphabet.mem_iff.mpr (show x ∈ w by rw [ew]; simp)
      rcases List.mem_cons.mp mem with e|hh
      · omega
      · exact Nat.lt_asymm lt ((List.pairwise_cons.mp sy).1 _ hh)
    have mem (z : Nat) : z ∈ nonTops w ↔ z ∈ m::ns := by
      have neT : t ∉ m::xs := fun hh =>
        Nat.lt_irrefl _ ((List.pairwise_append.mp s1).2.2 _ hh t (by simp))
      simp [nonTops,mem_tops,← alphabet.mem_iff,ns,internal,leaf]
      grind
    have ph : (rightParent f).getD m ∈ m::ns := by
      apply (mem _).mp
      cases w with
      | nil => contradiction
      | cons p r =>
        have e : p = (rightParent f).getD m := Option.some.inj hd
        rw [← e]
        simp [nonTops,mem_tops]
        rintro ⟨l,u,x,ew,_⟩
        have nd := v.nd
        rw [List.nodup_cons] at nd
        have m2 : p ∈ (l ++ [x,p] ++ u).tail := by
          cases l <;> simp
        rw [← ew] at m2
        exact nd.1 m2
    rw [internal_erase s vf pf ht,← Marks.update_map sorted ph]
    apply List.map_congr_left
    intro x _
    rw [change,hp,Marks.update_ext mem]
end P32.Position
