import BranchExact

namespace P32.Correction
open Forest Tree Entry

/-- In a strictly ordered alphabet this is the first leaf's one-based label rank.
The all-missing case returns length+1. -/
def leafRank (xs : List Nat) (g : Forest) : Nat :=
  (xs.takeWhile (fun x ↦ !(leaves g).contains x)).length + 1

inductive InvCase where
  | first
  | third
  | second
  deriving DecidableEq, Repr

/-- Definition 4 in priority order. The final case is the literal complement. -/
def invCase (v : Nat) (xs : List Nat) (h : Forest) : InvCase :=
  if leafRank (v::xs) h = 1 then .first
  else if leafRank (v::xs) h = 2 ∧ left v h + 1 < h.length then .third
  else .second

theorem rank_one (v : Nat) (xs : List Nat) (h : Forest) :
    leafRank (v::xs) h = 1 ↔ v ∈ leaves h := by
  by_cases e : v ∈ leaves h <;> simp [leafRank,e]

theorem rank_two (v x : Nat) (xs : List Nat) (h : Forest) :
    leafRank (v::x::xs) h = 2 ↔ v ∉ leaves h ∧ x ∈ leaves h := by
  by_cases e : v ∈ leaves h <;> by_cases e' : x ∈ leaves h <;>
    simp [leafRank,e,e'] <;> omega

/-- On valid sorted data, the minimum is an actual root and the final slot is
detected by equality, even when the smallest root is internal. -/
theorem rank_otherwise {v : Nat} {xs : List Nat} {h : Forest}
    (s : (v::xs).Pairwise (· < ·)) (vh : Valid h) (ph : (labels h).Perm (v::xs)) :
    invCase v xs h = .second ↔ leafRank (v::xs) h ≥ 3 ∨
      (leafRank (v::xs) h = 2 ∧ left v h + 1 = h.length) := by
  have lo : leastLabel v h := by
    refine ⟨ph.mem_iff.mpr (by simp),?_⟩
    intro y hy
    rcases List.mem_cons.mp (ph.mem_iff.mp hy) with rfl|h'
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp s).1 y h')
  obtain ⟨f,k,_,hi,i⟩ := exists_insertion vh lo
  obtain ⟨hl,_,_,hlen⟩ := i.new_slot hi
  have pos : 1 ≤ leafRank (v::xs) h := Nat.le_add_left _ _
  unfold invCase
  split <;> try split
  all_goals simp <;> omega

theorem rank_first_branch (v : Nat) (xs : List Nat) (f : Forest) :
    invCase v xs (node v [] :: f) = .first := by
  rw [invCase,if_pos ((rank_one _ _ _).mpr (by simp [leaves_cons]))]

theorem parent_in_labels (f : Forest) {x : Nat} (hp : rightParent f = some x) :
    x ∈ labels f := by
  induction f using rightParent.induct with
  | case1 => simp [rightParent] at hp
  | case2 => simp [rightParent] at hp
  | case3 y z r ih =>
    rw [rightParent] at hp
    rw [labels_cons]
    cases e : rightParent (z::r) with
    | none => simp [e] at hp; simp [hp]
    | some a =>
      simp [e] at hp
      subst a
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih e))
  | case4 u z r ih =>
    rw [rightParent] at hp
    cases u
    rw [labels_cons]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih hp))

/-- Nonterminal insertion positions force the smaller output not to have
its minimum as a leaf. The last position is handled by Otherwise even at rank 2. -/
theorem rank_second_branch {v x t a j : Nat} {xs : List Nat} {f g f' g' : Forest}
    (s : (v :: x :: (xs ++ [t])).Pairwise (· < ·))
    (vg : Valid g) (pg : (labels g).Perm (x :: (xs ++ [t])))
    (off : rightParent g ≠ none) (old : Insertion x (.block a j) f g)
    (smaller : Theta x xs t f f') (new : Insertion v (.block a j) f' g') :
    invCase v (x::xs) g' = .second := by
  obtain ⟨low,sx⟩ := List.pairwise_cons.mp s
  have vf : Valid f := by
    obtain ⟨l,c,r,rfl,rfl,_⟩ := old
    exact valid_promote vg
  have pf := ((perm_step old).symm.trans pg).cons_inv
  have back := smaller.eq_transport sx vf pf
  have sy := (List.pairwise_append.mp
    (show ((x::xs) ++ [t]).Pairwise (· < ·) from sx)).1
  obtain ⟨len,vf',pf',_,_⟩ :=
    transport_spec (List.pairwise_cons.mp sx).2 sy (by simp) vf pf
  rw [back] at len vf' pf'
  have hi' : above v f' := fun y hy ↦
    low y (List.mem_append_left [t] (pf'.mem_iff.mp hy))
  have lvs : leaves g' = leaves f' := by simpa using new.leaves_eq
  have no : v ∉ leaves g' := by
    rw [lvs]
    intro h
    have lab := (mem_labels _ _).mpr ⟨0,(mem_leaves _ _).mp h⟩
    exact Nat.lt_irrefl v (hi' v lab)
  rw [invCase, if_neg (fun h ↦ no ((rank_one _ _ _).mp h)), if_neg]
  rintro ⟨rank,ne⟩
  have hx := ((rank_two _ _ _ _).mp rank).2
  rw [lvs,←back] at hx
  have xt := (List.pairwise_cons.mp sx).1 t (by simp)
  have ls := (leaves_transport sx vf pf x (Nat.ne_of_lt xt)).mp hx
  have nx : x ∉ labels f := by
    intro hh
    exact Nat.lt_irrefl x ((List.pairwise_cons.mp sx).1 x (pf.mem_iff.mp hh))
  have rp : rightParent f = none := by
    rcases ls with h | h
    · cases eq : rightParent f with
      | none => rfl
      | some q =>
        simp [eq] at h
        subst q
        exact (nx (parent_in_labels _ eq)).elim
    · exact (nx ((mem_labels _ _).mpr ⟨0,(mem_leaves _ _).mp h⟩)).elim
  obtain ⟨hl,_,size,_⟩ := new.new_slot hi'
  simp only [Key.offset,Key.width] at hl size
  have rr : 0 < f.length - (a-1) - j := by omega
  have nt : touchesLast (tag f.length (.block a j)) = false := by
    rw [tag]
    cases e : f.length - (a-1) - j with
    | zero => omega
    | succ r => rfl
  rw [parent_step old,nt,if_neg (by decide),rp] at off
  exact off rfl

theorem rank_third_branch {v x : Nat} {xs : List Nat} {l p c r : Forest} {z y : Tree}
    (swap : node x [] :: l = p ++ [z]) (low : v < x)
    (hi : above v (l ++ node x (c ++ [y]) :: r)) :
    invCase v (x::xs) (p ++ node v (z :: c) :: y :: r) = .third := by
  have ins : Insertion v (.block (p.length+1) (c.length+1))
      (p ++ (z::c) ++ y::r) (p ++ node v (z::c) :: y::r) :=
    ⟨p,z::c,y::r,rfl,rfl,by simp [Key.ofSlot],by simp⟩
  have eq : p ++ (z::c) ++ y::r = node x [] :: (l ++ (c ++ [y]) ++ r) := by
    rw [← List.cons_append, ← List.cons_append,swap]
    simp [List.append_assoc]
  have lv := ins.leaves_eq
  rw [eq] at lv
  simp only [reduceCtorEq,↓reduceIte,leaves_cons,↓reduceIte] at lv
  have hx : x ∈ leaves (p ++ node v (z::c) :: y::r) := by rw [lv]; simp
  have nv : v ∉ leaves (p ++ node v (z::c) :: y::r) := by
    rw [lv]
    rw [List.mem_cons]
    refine not_or.mpr ⟨Nat.ne_of_lt low,?_⟩
    have old : Insertion x (.block (l.length+1) (c.length+1))
        (l ++ (c ++ [y]) ++ r) (l ++ node x (c ++ [y]) :: r) :=
      ⟨l,c++[y],r,rfl,rfl,by simp [Key.ofSlot],by simp⟩
    have eqn : leaves (l ++ node x (c ++ [y]) :: r) =
        leaves (l ++ (c ++ [y]) ++ r) := by simpa using old.leaves_eq
    rw [← eqn]
    intro hm
    have lab := (mem_labels _ _).mpr ⟨0,(mem_leaves _ _).mp hm⟩
    exact Nat.lt_irrefl _ (hi v lab)
  have high : above v p := by
    intro q hq
    have hm : q ∈ labels (node x [] :: l) := by
      rw [swap,labels_append]
      exact List.mem_append_left _ hq
    rw [labels_cons] at hm
    have nil : labels [] = [] := by simp [labels,contents]
    rw [nil,List.nil_append] at hm
    rcases List.mem_cons.mp hm with rfl|h
    · exact low
    · exact hi q (by rw [labels_append]; exact List.mem_append_left _ h)
  have pos := left_insert_min v p (z::c) (y::r) high
  have rank := (rank_two v x xs _).mpr ⟨nv,hx⟩
  rw [invCase,if_neg (by omega), if_pos]
  exact ⟨rank,by rw [pos,List.length_append,List.length_cons,List.length_cons]; omega⟩

end P32.Correction
