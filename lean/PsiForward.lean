import PsiData

namespace P32.Bijection
open Forest Tree Correction

theorem valid_join {a c : Forest} (va : Valid a) (vc : Valid c)
    (nd : (labels (a ++ c)).Nodup) (sep : ∀ x ∈ leaves a, ∀ y ∈ leaves c, x < y) :
    Valid (a ++ c) := by
  exact ⟨(increasing_append _ _).mpr ⟨va.inc,vc.inc⟩,nd, by
    rw [leaves_append,List.pairwise_append]
    exact ⟨va.ordered,vc.ordered,sep⟩⟩

theorem join_perm (u v : List Nat) (m t : Nat) :
    (m :: (v ++ (u ++ [t]))).Perm ((u ++ [m] ++ v) ++ [t]) := by
  have h₁ : (v ++ (u ++ [t])).Perm ((u ++ v) ++ [t]) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have h₂ : (u ++ [m] ++ v).Perm (m :: (u ++ v)) := by
    rw [List.append_assoc,List.singleton_append]
    exact List.perm_middle
  exact (h₁.cons m).trans ((h₂.append_right _).symm)

theorem join_spec {t m u v a c} (hw : Good t (u ++ [m] ++ v))
    (lo : ∀ x ∈ u ++ v, m < x) (ha : BSpec t u a) (hc : CSpec v c) :
    BSpec t (u ++ [m] ++ v) (node m (c ++ [a])) := by
  have pe : (labels [node m (c ++ [a])]).Perm ((u ++ [m] ++ v) ++ [t]) := by
    rw [labels_node,labels_append]
    exact ((hc.perm.append ha.perm).cons m).trans (join_perm u v m t)
  have low : above m (c ++ [a]) := by
    intro x hx
    rw [labels_append,List.mem_append] at hx
    rcases hx with h|h
    · exact lo x (List.mem_append_right _ (hc.perm.mem_iff.mp h))
    · rcases List.mem_append.mp (ha.perm.mem_iff.mp h) with hu|ht
      · exact lo x (List.mem_append_left _ hu)
      · obtain rfl := List.mem_singleton.mp ht
        exact hw.lt m (by simp)
  have allnd : (u ++ [m] ++ v ++ [t]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hw.nd,by simp,?_⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact Nat.ne_of_lt (hw.lt x hx)
  have nd := pe.symm.nodup allnd
  rw [labels_node,List.nodup_cons] at nd
  have sep : ∀ x ∈ leaves c, ∀ y ∈ leaves [a], x < y := by
    intro x hx y hy
    have xv := hc.perm.mem_iff.mp (leaf_label hx)
    rcases (ha.leaf y).mp hy with rfl | ht
    · exact hw.lt x (List.mem_append_right _ xv)
    · exact (hw.split lo).2.2 y ht x xv
  refine ⟨(valid_node_iff _ _).mpr ⟨low,valid_join hc.valid ha.valid nd.2 sep⟩,pe,?_,?_,?_⟩
  · intro z
    have nil : leaves [] = [] := by simp [leaves,contents]
    rw [leaves_cons,if_neg (by simp),nil,List.append_nil,leaves_append,List.mem_append,
      ha.leaf,hc.leaf,top_split_iff u v m z lo]
    grind
  · have ne : c ++ [a] ≠ [] := by simp
    have e : rightParent [node m (c ++ [a])] = some ((rightParent (c ++ [a])).getD m) := by
      cases q : c ++ [a] with
      | nil => exact (ne q).elim
      | cons b r => rw [rightParent]
    rw [e,parent_append c (by simp),ha.parent]
    cases u <;> simp
  · rw [child,List.length_append,hc.count,k_split u v m lo]
    simp [Nat.add_comm]

theorem Psi.spec {t w b} (p : Psi t w b) : BSpec t w b := by
  induction p with
  | empty => exact spec_empty _
  | step h lo l r ihl ihr => exact join_spec h lo ihl (turn_spec r.good ihr).1

theorem Psi.sorted_spec {t w p f} (h : Psi t w (node p f)) (ne : w ≠ []) :
    ∃ xs, ord w = p :: xs ∧ Valid f ∧ (labels f).Perm (xs ++ [t]) ∧
      f.length = k w ∧ (∀ z, z ∈ leaves f ↔ z = t ∨ Top w z) ∧
      w.head? = some ((rightParent f).getD p) := by
  obtain ⟨xs,e,perm,nf,hd⟩ := nonempty_node h.good h.spec ne
  refine ⟨xs,e,((valid_node_iff _ _).mp h.spec.valid).2,perm,h.spec.count,?_,hd⟩
  intro z
  have leaf := h.spec.leaf z
  have nil : leaves [] = [] := by simp [leaves,contents]
  rwa [leaves_cons,if_neg nf,nil,List.append_nil] at leaf

theorem min_split {w : List Nat} (ne : w ≠ []) (nd : w.Nodup) :
    ∃ u m v, w = u ++ [m] ++ v ∧ ∀ x ∈ u ++ v, m < x := by
  let m := w.min ne
  obtain ⟨u,v,e⟩ := List.mem_iff_append.mp (List.min_mem ne)
  refine ⟨u,m,v,by rw [List.append_assoc,List.singleton_append]; exact e,?_⟩
  have pp : w.Perm (m :: (u ++ v)) := by
    exact (List.Perm.of_eq e).trans List.perm_middle
  have na := (List.nodup_cons.mp (pp.nodup nd)).1
  intro x hx
  have xw := pp.mem_iff.mpr (List.mem_cons_of_mem m hx)
  exact Nat.lt_of_le_of_ne (List.min_le_of_mem xw) (fun eq ↦ na (eq.symm ▸ hx))

theorem exists_psi {t w} (h : Good t w) : ∃ b, Psi t w b := by
  by_cases ne : w = []
  · subst w; exact ⟨_,.empty⟩
  obtain ⟨u,m,v,e,lo⟩ := min_split ne h.nd
  subst w
  obtain ⟨hu,hv,_⟩ := h.split lo
  obtain ⟨a,pa⟩ := exists_psi hu
  obtain ⟨b,pb⟩ := exists_psi hv
  exact ⟨_,.step h lo pa pb⟩
termination_by w.length
decreasing_by all_goals rw [e]; simp <;> omega

theorem min_split_unique {u v u' v' : List Nat} {m m' : Nat}
    (h : ∀ x ∈ u ++ v, m < x) (h' : ∀ x ∈ u' ++ v', m' < x)
    (e : u ++ [m] ++ v = u' ++ [m'] ++ v') :
    u = u' ∧ m = m' ∧ v = v' := by
  have low {a b : List Nat} {x : Nat} (hx : ∀ y ∈ a ++ b, x < y) :
      ∀ y ∈ a ++ [x] ++ b, x ≤ y := by
    simp only [List.mem_append,List.mem_singleton] at hx ⊢
    intro y hy
    rcases hy with (ha | rfl) | hb
    · exact Nat.le_of_lt (hx _ (Or.inl ha))
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (hx _ (Or.inr hb))
  have em := Nat.le_antisymm (low h m' (by rw [e]; simp)) (low h' m (by rw [←e]; simp))
  subst m'
  have index {a b : List Nat} (ha : ∀ x ∈ a ++ b, m < x) :
      (a ++ [m] ++ b).idxOf m = a.length := by
    have na : m ∉ a := fun hm ↦ Nat.lt_irrefl m (ha m (List.mem_append_left _ hm))
    simp [List.append_assoc,List.idxOf_append,na]
  have el : u.length = u'.length := by rw [← index h,e,index h']
  rw [List.append_assoc,List.append_assoc] at e
  obtain ⟨eu,ev⟩ := List.append_inj e el
  exact ⟨eu,rfl,(List.cons.inj ev).2⟩

theorem Psi.unique {t w b} (p : Psi t w b) {w' b'} (q : Psi t w' b') (eq : w = w') :
    b = b' := by
  induction p generalizing w' b' with
  | empty =>
    cases q with
    | empty => rfl
    | step => simp at eq
  | step h lo pl pr ihl ihr =>
    cases q with
    | empty => simp at eq
    | step _ lo' ql qr =>
      obtain ⟨rfl,rfl,rfl⟩ := min_split_unique lo lo' eq
      rw [ihl ql rfl,ihr qr rfl]

end P32.Bijection
