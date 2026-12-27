import Parent

namespace P32.Correction
open Forest Tree Entry

theorem encode_edge {x : Nat} {f g : Forest} {k : Forest.Key} (xs : List Nat)
    (i : Insertion x k f g) (h : above x f) :
    encode (x :: xs) g = tag f.length k :: encode xs f := by
  rw [encode,i.recover_eq h]

theorem add_final {x : Nat} {f g : Forest} {k : Forest.Key}
    (i : Insertion x k f g) (z : Tree) : Insertion x k (f ++ [z]) (g ++ [z]) := by
  obtain ⟨a,c,r,rfl,rfl,rfl,hl⟩ := i
  exact ⟨a,c,r ++ [z],List.append_assoc _ _ _,by simp, rfl,hl⟩

theorem push_final {n : Nat} {k : Forest.Key} (hk : k.legal n) (c : Code) :
    push (tag (n+1) k) (leaf::c) = leaf :: tag n k :: c := by
  cases k with
  | leaf => rfl
  | block a j =>
    rw [Key.legal] at hk
    simp only [tag]
    rw [show n+1-(a-1)-j = (n-(a-1)-j)+1 by omega]
    rfl

/-- Branch (i): a maximal root leaf disappears, and a new minimum leaf enters. -/
theorem correct_end {xs : List Nat} {t : Nat} {f : Forest}
    (s : (xs ++ [t]).Pairwise (· < ·)) (vf : Valid f) (pf : (labels f).Perm xs) :
    correct (encode (xs ++ [t]) (f ++ [node t []])) = leaf :: encode xs f := by
  induction xs generalizing f with
  | nil =>
    cases f with
    | nil =>
      have st : Insertion t .leaf [] [node t []] := ⟨[],[],[],rfl,rfl,rfl,by simp⟩
      rw [List.nil_append,List.nil_append,encode_edge [] st (by simp [above,labels,contents])]
      rfl
    | cons h r => cases h; simp [labels_cons] at pf
  | cons x xs ih =>
    rw [List.cons_append,List.pairwise_cons] at s
    have least : leastLabel x f := by
      refine ⟨pf.mem_iff.mpr (by simp),fun y hy => ?_⟩
      rcases List.mem_cons.mp (pf.mem_iff.mp hy) with rfl|h
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (s.1 y (List.mem_append_left _ h))
    obtain ⟨g,k,vg,hi,i⟩ := exists_insertion vf least
    have pg := ((perm_step i).symm.trans pf).cons_inv
    have hh : above x (g ++ [node t []]) := by
      intro y hy
      rw [labels_append,labels_cons] at hy
      rcases List.mem_append.mp hy with h|h
      · exact hi _ h
      · simp [labels,contents] at h
        exact s.1 _ (by simp [h])
    rw [List.cons_append,encode_edge _ (add_final i _) hh,encode_edge _ i hi,
      correct,ih s.2 vg pg,List.length_append,List.length_singleton,push_final i.spec.1]

theorem first_branch {xs : List Nat} {t : Nat} {f : Forest} (v : Nat)
    (s : (xs ++ [t]).Pairwise (· < ·)) (vf : Valid f) (pf : (labels f).Perm xs) :
    transport (xs ++ [t]) (v::xs) (f ++ [node t []]) = node v [] :: f := by
  have sx := (List.pairwise_append.mp s).1
  rw [transport,correct_end s vf pf,decode,(encode_spec sx vf pf).2.2]
  rfl

theorem head_forces_parent {xs : List Nat} {f : Forest} {u : Code}
    (s : xs.Pairwise (· < ·)) (vf : Valid f) (pf : (labels f).Perm xs)
    (eq : correct (encode xs f) = leaf :: u) : rightParent f = none := by
  have h := (encode_spec s vf pf).2.1
  have rank (x : Nat) := rightParent_rank s vf pf x
  cases he : encode xs f with
  | nil => simp [he,correct] at eq
  | cons e t =>
    rw [he] at eq h
    have hb := bits_correct e t _ h
    rw [eq] at hb
    have hp : parent (e::t) = 0 := by
      cases hp : parent (e::t) with
      | zero => rfl
      | succ n => simp [hp,bits,isLeaf] at hb
    cases pr : rightParent f with
    | none => rfl
    | some x =>
      have hh := rank (x+1)
      simp [he,hp,pr] at hh

/-- Branch (ii), including an interval that covers the previous last root. -/
theorem second_branch {xs ys : List Nat} {f g : Forest} {x a j : Nat} (v : Nat)
    (s : xs.Pairwise (· < ·)) (vf : Valid f) (pf : (labels f).Perm xs)
    (hi : above x f) (i : Insertion x (.block a j) f g) (off : rightParent g ≠ none) :
    transport (x::xs) (v::ys) g = grow v (.block a j) (transport xs ys f) := by
  have hk := i.spec.1
  rw [Key.legal] at hk
  have step : push (tag f.length (.block a j)) (correct (encode xs f)) =
      tag f.length (.block a j) :: correct (encode xs f) := by
    cases ec : correct (encode xs f) with
    | nil => simp [push,tag]
    | cons h t =>
      cases h with
      | block l d r => simp [push,tag]
      | leaf =>
        have rp := head_forces_parent s vf pf ec
        have tt : touchesLast (tag f.length (.block a j)) = true := by
          rw [parent_step i,rp] at off
          split at off <;> simp_all
        simp only [tag] at tt ⊢
        cases hh : f.length - (a-1) - j with
        | zero => rfl
        | succ n => simp [hh,touchesLast] at tt
  have ke : key (tag f.length (.block a j)) = .block a j := by
    simp only [tag,key,Key.block.injEq]; omega
  rw [transport,encode_edge _ i hi,correct,step,decode,ke,transport]

/-- Branch (iii) in cut coordinates. For the smaller image, add a new first leaf
before the insertion at the unchanged position. This includes the old left
neighbour and excludes the old last child. -/
theorem third_branch {xs ys : List Nat} {f : Forest} {x : Nat} (v : Nat)
    (s : xs.Pairwise (· < ·)) (vf : Valid f) (pf : (labels f).Perm xs)
    (hi : above x f) (off : rightParent f ≠ none) :
    ∃ a d r t, correct (encode xs f) = block a d r :: t ∧
      transport xs (x::ys) f = grow x (.block (a+1) (d+1)) (decode ys t) ∧
      transport (x::xs) (v::x::ys) (node x [] :: f) =
        grow v (.block (a+1) (d+1)) (node x [] :: decode ys t) := by
  have i : Insertion x .leaf f (node x []::f) := ⟨[],[],f,rfl,rfl,rfl,by simp⟩
  have h := (length_correct (encode xs f)).trans (encode_spec s vf pf).1
  cases ec : correct (encode xs f) with
  | nil =>
    rw [ec] at h
    have hn : labels f = [] := List.eq_nil_of_length_eq_zero (pf.length_eq.trans h.symm)
    cases f with
    | nil => simp [rightParent] at off
    | cons u r => cases u; simp [labels_cons] at hn
  | cons e t =>
    cases e with
    | leaf => exact (off (head_forces_parent s vf pf ec)).elim
    | block a d r =>
      refine ⟨a,d,r,t,rfl,?_,?_⟩
      · rw [transport,ec,decode]; rfl
      · rw [transport,encode_edge _ i hi,correct,ec]
        rfl
end P32.Correction
