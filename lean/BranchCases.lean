import Branch

/- Definition 3 on actual labels. The input labels are xs ++ [t] and the output
labels are v :: xs, so t denotes the last leaf and v the former virtual root.
The recursive relation below uses no operation code and does not call transport. -/
namespace P32.Correction
open Forest Tree Entry

theorem final_tree {f : Forest} (hn : f ≠ []) : ∃ a z, f = a ++ [z] := by
  cases e : f.reverse with
  | nil => simp [hn] at e
  | cons z a => exact ⟨a.reverse,z,by simpa using congrArg List.reverse e⟩

theorem largest_leaf {f : Forest} {t : Nat} (hi : Increasing f)
    (mem : t ∈ labels f) (max : ∀ x ∈ labels f, x ≤ t) : t ∈ leaves f := by
  induction f using contents.induct with
  | case1 => simp [labels,contents] at mem
  | case2 m c r ihc ihr =>
    rw [Increasing] at hi
    simp only [labels_cons,List.mem_cons,List.mem_append] at mem max
    rw [leaves_cons]
    rcases mem with rfl|hc|hr
    · have empty : c = [] := by
        cases c with
        | nil => rfl
        | cons u q =>
          cases u with
          | node x d =>
            have lt : t < x := hi.1 (x,d.length) (by simp [contents])
            have le := max x (Or.inr (Or.inl (by simp [labels_cons])))
            omega
      simp [empty]
    · have ne : c ≠ [] := by intro e; simp [e,labels,contents] at hc
      rw [if_neg ne]
      exact List.mem_append_left _ (ihc hi.2.1 hc (fun _ h ↦ max _ (Or.inr (Or.inl h))))
    · have hh := ihr hi.2.2 hr (fun _ h ↦ max _ (Or.inr (Or.inr h)))
      split <;> simp [hh]

theorem rightParent_none_iff {xs : List Nat} {t : Nat} {f : Forest}
    (s : (xs ++ [t]).Pairwise (· < ·)) (vf : Valid f) (pf : (labels f).Perm (xs ++ [t])) :
    rightParent f = none ↔ ∃ a, f = a ++ [node t []] := by
  constructor
  · intro h
    have mem := pf.mem_iff.mpr (List.mem_append_right xs (List.mem_singleton.mpr (rfl : t = t)))
    have max : ∀ x ∈ labels f, x ≤ t := by
      intro x hx
      rcases List.mem_append.mp (pf.mem_iff.mp hx) with hx|hx
      · exact Nat.le_of_lt ((List.pairwise_append.mp s).2.2 x hx t (by simp))
      · exact Nat.le_of_eq (List.mem_singleton.mp hx)
    have lt := largest_leaf vf.inc mem max
    have hn : f ≠ [] := by intro e; simp [e,labels,contents] at mem
    obtain ⟨a,⟨y,c⟩,rfl⟩ := final_tree hn
    rw [parent_append a (by simp)] at h
    cases c with
    | cons u r => simp [rightParent] at h
    | nil =>
      have last : leaves [node y []] = [y] := by simp [leaves,contents]
      have ord := vf.ordered
      rw [leaves_append,last] at ord lt
      rcases List.mem_append.mp lt with hx|hx
      · have sm := (List.pairwise_append.mp ord).2.2 t hx y (by simp)
        have le := max y (by simp [labels_append,labels_cons])
        omega
      · rw [List.mem_singleton.mp hx]
        exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    rw [parent_append a (by simp),rightParent]

theorem valid_before_last {a : Forest} {z : Tree} (v : Valid (a ++ [z])) :
    Valid a := by
  obtain ⟨hi,nd,ord⟩ := v
  rw [increasing_append] at hi
  rw [labels_append,List.nodup_append] at nd
  rw [leaves_append,List.pairwise_append] at ord
  exact ⟨hi.1,nd.1,ord.1⟩

/-- Third-branch local list identity. The leaf x is put at the far left.
The last of x::l, possibly x itself, moves under the new node as first child.
The former final child y becomes its immediate right neighbour. -/
theorem third_lists {a d : Nat} {f : Forest} (x v : Nat)
    (hk : (Key.block (a+1) (d+1)).legal f.length) :
    ∃ l p c r : Forest, ∃ z y : Tree,
      l.length = a ∧ c.length = d ∧ f = l ++ (c ++ [y]) ++ r ∧
      node x [] :: l = p ++ [z] ∧
      grow x (.block (a+1) (d+1)) f = l ++ node x (c ++ [y]) :: r ∧
      grow v (.block (a+1) (d+1)) (node x [] :: f) =
        p ++ node v (z :: c) :: y :: r := by
  have h := grow_insertion x hk
  obtain ⟨l,b,r,ef,eout,ek,hl⟩ := h
  have nb : b ≠ [] := by intro e; simp [e,Key.ofSlot] at ek
  obtain ⟨c,y,rfl⟩ := final_tree nb
  obtain ⟨p,z,ep⟩ := final_tree (show node x [] :: l ≠ [] by simp)
  simp only [Key.ofSlot, List.length_append,List.length_singleton,Nat.succ_ne_zero,
    ↓reduceIte,Key.block.injEq] at ek
  have el : l.length = a := by omega
  have ed : c.length = d := by omega
  refine ⟨l,p,c,r,z,y,el,ed,ef,ep,eout,?_⟩
  have len := congrArg List.length ep
  simp only [List.length_cons,List.length_append,List.length_nil] at len
  have step : Insertion v (.block (a+1) (d+1)) (node x [] :: f)
      (p ++ node v (z :: c) :: y :: r) := by
    refine ⟨p,z::c,y::r,?_,rfl,?_,by simp⟩
    · rw [ef, ← List.cons_append, ← List.cons_append, ep]
      simp [List.append_assoc]
    · simp only [Key.ofSlot,List.length_cons, Nat.succ_ne_zero,↓reduceIte,Key.block.injEq]
      omega
  exact step.spec.2

inductive Theta : Nat → List Nat → Nat → Forest → Forest → Prop where
  | first (v t : Nat) (xs : List Nat) (f : Forest) :
      Theta v xs t (f ++ [node t []]) (node v [] :: f)
  | second {v x t a j : Nat} {xs : List Nat} {f g f' g' : Forest}
      (off : rightParent g ≠ none) (old : Insertion x (.block a j) f g)
      (smaller : Theta x xs t f f') (new : Insertion v (.block a j) f' g') :
      Theta v (x::xs) t g g'
  | third {v x t : Nat} {xs : List Nat} {f l p c r : Forest} {z y : Tree}
      (off : rightParent (node x [] :: f) ≠ none)
      (smaller : Theta x xs t f (l ++ node x (c ++ [y]) :: r))
      (swap : node x [] :: l = p ++ [z]) :
      Theta v (x::xs) t (node x [] :: f) (p ++ node v (z :: c) :: y :: r)

/-- The branch assumptions of Definition 3 are exhaustive on every nonempty
valid input. Induction follows the actual sorted alphabet. -/
theorem transport_theta {v t : Nat} {xs : List Nat} {g : Forest}
    (s : (v :: (xs ++ [t])).Pairwise (· < ·)) (vg : Valid g)
    (pg : (labels g).Perm (xs ++ [t])) :
    Theta v xs t g (transport (xs ++ [t]) (v::xs) g) := by
  induction xs generalizing v g with
  | nil =>
    have h : rightParent g = none := by
      have lo : leastLabel t g := by
        refine ⟨pg.mem_iff.mpr (by simp),?_⟩
        intro x hx
        have eq := pg.mem_iff.mp hx
        simp at eq
        omega
      obtain ⟨f,k,vf,hi,i⟩ := exists_insertion vg lo
      have pf := ((perm_step i).symm.trans pg).cons_inv
      have ef : f = [] := by
        cases f with
        | nil => rfl
        | cons u r => cases u; simp [labels_cons] at pf
      have hk := i.spec.1
      have e := i.spec.2
      subst f
      have ek := (legal_empty_iff k).mp hk
      rw [← e, ek]
      simp [grow,rightParent]
    obtain ⟨f,rfl⟩ := (rightParent_none_iff (List.pairwise_cons.mp s).2 vg pg).mp h
    rw [labels_append,labels_cons] at pg
    have nil : labels [] = [] := by simp [labels,contents]
    rw [nil,List.append_nil] at pg
    have pf := (List.perm_append_right_iff [t]).mp pg
    rw [first_branch v (List.pairwise_cons.mp s).2 (valid_before_last vg) pf]
    exact .first _ _ _ _
  | cons x xs ih =>
    have sx := (List.pairwise_cons.mp s).2
    by_cases on : rightParent g = none
    · obtain ⟨f,rfl⟩ := (rightParent_none_iff sx vg pg).mp on
      rw [labels_append,labels_cons] at pg
      have nil : labels [] = [] := by simp [labels,contents]
      rw [nil,List.append_nil] at pg
      have pf := (List.perm_append_right_iff [t]).mp pg
      rw [first_branch v sx (valid_before_last vg) pf]
      exact .first _ _ _ _
    rw [List.cons_append] at sx pg ⊢
    obtain ⟨low,ss⟩ := List.pairwise_cons.mp sx
    have lo : leastLabel x g := by
      refine ⟨pg.mem_iff.mpr (by simp),?_⟩
      intro y hy
      rcases List.mem_cons.mp (pg.mem_iff.mp hy) with rfl|hy
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (low y hy)
    obtain ⟨f,k,vf,hi,i⟩ := exists_insertion vg lo
    have pf := ((perm_step i).symm.trans pg).cons_inv
    have small := ih sx vf pf
    have sy : (x::xs).Pairwise (· < ·) := (List.pairwise_append.mp
      (show ((x::xs) ++ [t]).Pairwise (· < ·) from sx)).1
    have len : (xs ++ [t]).length = (x::xs).length := by simp
    cases k with
    | block a j =>
      have size := (transport_spec ss sy len vf pf).1
      have legal : (Key.block a j).legal (transport (xs ++ [t]) (x::xs) f).length := by
        rw [size]
        exact i.spec.1
      rw [second_branch v ss vf pf hi i on]
      exact .second on i small (grow_insertion v legal)
    | leaf =>
      have eq : node x [] :: f = g := i.spec.2
      subst g
      have off : rightParent f ≠ none := by
        cases f with
        | nil => simp [rightParent] at on
        | cons u f => rwa [rightParent] at on
      obtain ⟨a,d,r,tail,code,one,two⟩ := third_branch (ys := xs) v ss vf pf hi off
      obtain ⟨lenC,fitsC,_⟩ := encode_spec ss vf pf
      have clen := (length_correct _).trans (lenC.trans len)
      have fit := (correct_fits _ _).mpr fitsC
      rw [code] at clen fit
      rw [fits] at fit
      have base := (decode_spec (List.pairwise_cons.mp sy).2 (Nat.succ.inj clen) fit.2).1
      have legal : (Key.block (a+1) (d+1)).legal (decode xs tail).length := by
        rw [Key.legal,base]
        omega
      obtain ⟨l,p,c,s',z,y,_,_,_,swap,e1,e2⟩ := third_lists x v legal
      rw [one,e1] at small
      rw [two,e2]
      exact .third on small swap

end P32.Correction
