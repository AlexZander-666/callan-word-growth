import PsiRestore

namespace P32.Bijection
open Forest Tree Correction

/-- Each label lies weakly below some leaf in value. -/
theorem bounded_by_leaf {f : Forest} (inc : Increasing f) {x : Nat}
    (hx : x ∈ labels f) : ∃ y ∈ leaves f, x ≤ y := by
  induction f using contents.induct with
  | case1 => simp [labels,contents] at hx
  | case2 p c r ihc ihr =>
    rw [Increasing] at inc
    rw [labels_cons,List.mem_cons,List.mem_append] at hx
    rw [leaves_cons]
    by_cases ec : c = []
    · subst c
      rw [if_pos rfl]
      rcases hx with rfl|hc|hr
      · exact ⟨x,by simp,Nat.le_refl _⟩
      · simp [labels,contents] at hc
      · obtain ⟨y,hy,le⟩ := ihr inc.2.2 hr
        exact ⟨y,List.mem_cons_of_mem _ hy,le⟩
    · rw [if_neg ec]
      rcases hx with rfl|hc|hr
      · obtain ⟨y,hy⟩ := exists_leaf c ec
        exact ⟨y,List.mem_append_left _ hy,
          Nat.le_of_lt (inc.1 (y,0) ((mem_leaves _ _).mp hy))⟩
      · obtain ⟨y,hy,le⟩ := ihc inc.2.1 hc
        exact ⟨y,List.mem_append_left _ hy,le⟩
      · obtain ⟨y,hy,le⟩ := ihr inc.2.2 hr
        exact ⟨y,List.mem_append_right _ hy,le⟩

theorem valid_parts {f g : Forest} (v : Valid (f ++ g)) :
    Valid f ∧ Valid g ∧ ∀ x ∈ labels f, ∀ y ∈ leaves g, x < y := by
  obtain ⟨inc,nd,ord⟩ := v
  rw [increasing_append] at inc
  rw [labels_append,List.nodup_append] at nd
  rw [leaves_append,List.pairwise_append] at ord
  refine ⟨⟨inc.1,nd.1,ord.1⟩,⟨inc.2,nd.2.1,ord.2.1⟩,?_⟩
  intro x hx y hy
  obtain ⟨z,hz,le⟩ := bounded_by_leaf inc.1 hx
  exact Nat.lt_of_le_of_lt le (ord.2.2 z hz y hy)

theorem target_parts {t m : Nat} {c : Forest} {a : Tree}
    (v : Target t (node m (c ++ [a]))) :
    Target t a ∧ Valid c ∧ (∀ x ∈ labels c, x < t) ∧
      ∀ x ∈ labels c, ∀ y ∈ leaves [a], x < y := by
  obtain ⟨lo,vc⟩ := (valid_node_iff _ _).mp v.valid
  obtain ⟨vf,va,sep⟩ := valid_parts vc
  have high := v.upper
  have mem := v.sentinel
  rw [labels_node,labels_append] at high mem
  have up : ∀ x ∈ labels [a], x ≤ t :=
    fun x hx ↦ high x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  obtain ⟨y,hy⟩ := exists_leaf [a] (by simp)
  have lt : ∀ x ∈ labels c, x < t :=
    fun x hx ↦ Nat.lt_of_lt_of_le (sep x hx y hy) (up y (leaf_label hy))
  refine ⟨⟨va,?_,up⟩,vf,lt,sep⟩
  rcases List.mem_cons.mp mem with he | h
  · have hl := lo y (by rw [labels_append]; exact List.mem_append_right _ (leaf_label hy))
    have hu := up y (leaf_label hy)
    omega
  · rcases List.mem_append.mp h with h|h
    · exact (Nat.lt_irrefl _ (lt _ h)).elim
    · exact h

theorem join_psi {t m : Nat} {u v : List Nat} {a b : Tree}
    (g : Target t (node m (turn t v b ++ [a]))) (l : Psi t u a) (r : Psi t v b) :
    Psi t (u ++ [m] ++ v) (node m (turn t v b ++ [a])) := by
  obtain ⟨lo,_⟩ := (valid_node_iff _ _).mp g.valid
  obtain ⟨_,_,_,sep⟩ := target_parts g
  have pc := (turn_spec r.good r.spec).1.perm
  have pa := l.spec.perm
  have perm : (labels [node m (turn t v b ++ [a])]).Perm (u ++ [m] ++ v ++ [t]) := by
    rw [labels_node,labels_append]
    exact ((pc.append pa).cons m).trans (join_perm _ _ _ _)
  have nd := List.nodup_append.mp (perm.nodup g.valid.distinct)
  have least : ∀ x ∈ u ++ v, m < x := by
    intro x hx
    apply lo
    rw [labels_append]
    rcases List.mem_append.mp hx with hu|hv
    · exact List.mem_append_right _ (pa.mem_iff.mpr (List.mem_append_left _ hu))
    · exact List.mem_append_left _ (pc.mem_iff.mpr hv)
  refine Psi.step ⟨nd.1,?_,?_⟩ least l r
  · intro x hx
    have hu := g.upper x (perm.mem_iff.mpr (List.mem_append_left _ hx))
    exact Nat.lt_of_le_of_ne hu (nd.2.2 x hx t (by simp))
  · apply (split_iff_strict u v m least nd.1).mpr
    refine ⟨l.good.ok,r.good.ok,?_⟩
    intro y hy x hx
    exact sep x (pc.mem_iff.mpr hx) y ((l.spec.leaf _).mpr (Or.inr hy))

theorem last_part (f : Forest) (ne : f ≠ []) : ∃ c a, f = c ++ [a] := by
  cases e : f.reverse with
  | nil => simp [ne] at e
  | cons a c => exact ⟨c.reverse,a,by simpa using congrArg List.reverse e⟩

theorem onto_aux (n : Nat) {t b} (g : Target t b)
    (bound : (labels [b]).length < n) : ∃ w, Psi t w b := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    cases b with
    | node m f =>
      by_cases ne : f = []
      · subst f
        have em := g.sentinel
        simp [labels,contents] at em
        subst m
        exact ⟨[],.empty⟩
      obtain ⟨c,a,eq⟩ := last_part f ne
      subst f
      obtain ⟨va,vc,lt,_⟩ := target_parts g
      obtain ⟨vb,pb,_⟩ := restore_spec vc lt
      have bp := pb.length_eq
      have na : 0 < (labels [a]).length := by cases a; simp [labels_node]
      simp only [labels_node,labels_append,List.length_append,List.length_cons,
        List.length_nil] at bound bp
      obtain ⟨u,pu⟩ := ih va (by omega)
      obtain ⟨v,pv⟩ := ih vb (by omega)
      have ec := turn_restore vc lt pv
      have gg : Target t (node m (turn t v (restore t c) ++ [a])) := by rw [ec]; exact g
      exact ⟨_,by simpa only [ec] using join_psi gg pu pv⟩

theorem exists_word {t b} (g : Target t b) : ∃ w, Psi t w b :=
  onto_aux ((labels [b]).length + 1) g (Nat.lt_succ_self _)

end P32.Bijection
