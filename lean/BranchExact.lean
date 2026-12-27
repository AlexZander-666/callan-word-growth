import BranchCases

namespace P32.Correction
open Forest Tree Entry

theorem tail_valid {x : Nat} {f g : Forest} {k : Forest.Key}
    (i : Insertion x k f g) (vg : Valid g) : Valid f := by
  obtain ⟨a,c,r,rfl,rfl,_⟩ := i
  exact valid_promote vg

theorem recursive_edge {x : Nat} {xs : List Nat} {f g : Forest} {k : Forest.Key}
    (i : Insertion x k f g) (s : (x::xs).Pairwise (· < ·)) (vg : Valid g)
    (pg : (labels g).Perm (x::xs)) :
    Valid f ∧ (labels f).Perm xs ∧ above x f := by
  have perm := ((perm_step i).symm.trans pg).cons_inv
  exact ⟨tail_valid i vg,perm,fun y hy ↦ (List.pairwise_cons.mp s).1 y (perm.mem_iff.mp hy)⟩

theorem third_grow_eq {x v : Nat} {l p c r : Forest} {z y : Tree}
    (swap : node x [] :: l = p ++ [z]) :
    grow v (.block (l.length+1) (c.length+1)) (node x [] :: (l ++ (c ++ [y]) ++ r)) =
      p ++ node v (z :: c) :: y :: r := by
  have len := congrArg List.length swap
  simp only [List.length_cons,List.length_append,List.length_nil] at len
  have i : Insertion v (.block (l.length+1) (c.length+1))
      (node x [] :: (l ++ (c ++ [y]) ++ r)) (p ++ node v (z :: c) :: y :: r) := by
    refine ⟨p,z::c,y::r,?_,rfl,?_,by simp⟩
    · rw [← List.cons_append, ← List.cons_append, swap]
      simp [List.append_assoc]
    · simp only [Key.ofSlot,List.length_cons,Nat.succ_ne_zero,↓reduceIte,Key.block.injEq]
      simp; omega
  exact i.spec.2

theorem Theta.eq_transport {v t : Nat} {xs : List Nat} {g h : Forest}
    (th : Theta v xs t g h) (s : (v :: (xs ++ [t])).Pairwise (· < ·)) (vg : Valid g)
    (pg : (labels g).Perm (xs ++ [t])) : transport (xs ++ [t]) (v::xs) g = h := by
  induction th with
  | first v t xs f =>
    have vf : Valid f := by
      obtain ⟨hi,nd,ord⟩ := vg
      rw [increasing_append] at hi
      rw [labels_append,List.nodup_append] at nd
      rw [leaves_append,List.pairwise_append] at ord
      exact ⟨hi.1,nd.1,ord.1⟩
    have nil : labels [] = [] := by simp [labels,contents]
    rw [labels_append,labels_cons,nil,List.append_nil] at pg
    exact first_branch v (List.pairwise_cons.mp s).2 vf ((List.perm_append_right_iff [t]).mp pg)
  | @second v x t a j xs f g f' g' off old sm new ih =>
    have sx := (List.pairwise_cons.mp s).2
    rw [List.cons_append] at sx pg ⊢
    obtain ⟨vf,pf,hi⟩ := recursive_edge old sx vg pg
    rw [second_branch v (List.pairwise_cons.mp sx).2 vf pf hi old off, ih sx vf pf]
    exact new.spec.2
  | @third v x t xs f l p c r z y off sm swap ih =>
    have sx := (List.pairwise_cons.mp s).2
    rw [List.cons_append] at sx pg ⊢
    have i : Insertion x .leaf f (node x []::f) := ⟨[],[],f,rfl,rfl,rfl,by simp⟩
    obtain ⟨vf,pf,hi⟩ := recursive_edge i sx vg pg
    have notEnd : rightParent f ≠ none := by
      cases f with
      | nil => simp [rightParent] at off
      | cons u f => rwa [rightParent] at off
    have ss := (List.pairwise_cons.mp sx).2
    have sy : (x::xs).Pairwise (· < ·) := (List.pairwise_append.mp
      (show ((x::xs) ++ [t]).Pairwise (· < ·) from sx)).1
    obtain ⟨a,d,r₀,tail,code,one,two⟩ := third_branch (ys := xs) v ss vf pf hi notEnd
    obtain ⟨lenC,fitsC,_⟩ := encode_spec ss vf pf
    have clen := (length_correct _).trans (lenC.trans
      (show (xs ++ [t]).length = (x::xs).length by simp))
    have fit := (correct_fits _ _).mpr fitsC
    rw [code] at clen fit
    rw [fits] at fit
    obtain ⟨len,_,perm,_⟩ := decode_spec (List.pairwise_cons.mp sy).2 (Nat.succ.inj clen) fit.2
    have legal : (Key.block (a+1) (d+1)).legal (decode xs tail).length := by
      rw [Key.legal,len]
      omega
    have hi' : above x (decode xs tail) :=
      fun q hq ↦ (List.pairwise_cons.mp sy).1 q (perm.mem_iff.mp hq)
    have j : Insertion x (.block (l.length+1) (c.length+1))
        (l ++ (c ++ [y]) ++ r) (l ++ node x (c ++ [y]) :: r) :=
      ⟨l,c++[y],r,rfl,rfl,by simp [Key.ofSlot],by simp⟩
    have eq := one.symm.trans (ih sx vf pf)
    have j' : Insertion x (.block (l.length+1) (c.length+1))
        (l ++ (c ++ [y]) ++ r) (grow x (.block (a+1) (d+1)) (decode xs tail)) := by
      rw [eq]
      exact j
    have pe := (perm_step j').symm.trans (perm_step (grow_insertion x legal))
    have hj : above x (l ++ (c ++ [y]) ++ r) :=
      fun q hq ↦ hi' q (pe.cons_inv.mem_iff.mp hq)
    obtain ⟨ef,ek⟩ := grow_injective hi' legal hj j.spec.1 (eq.trans j.spec.2.symm)
    rw [two,ef,ek]
    exact third_grow_eq swap

theorem theta_iff {v t : Nat} {xs : List Nat} {g h : Forest}
    (s : (v :: (xs ++ [t])).Pairwise (· < ·)) (vg : Valid g)
    (pg : (labels g).Perm (xs ++ [t])) :
    Theta v xs t g h ↔ transport (xs ++ [t]) (v::xs) g = h := by
  exact ⟨fun th ↦ th.eq_transport s vg pg,fun eq ↦ eq ▸ transport_theta s vg pg⟩

theorem theta_inverse_iff {v t : Nat} {xs : List Nat} {g h : Forest}
    (s : (v :: (xs ++ [t])).Pairwise (· < ·)) (vg : Valid g)
    (pg : (labels g).Perm (xs ++ [t])) (vh : Valid h) (ph : (labels h).Perm (v::xs)) :
    Theta v xs t g h ↔ reverseTransport (xs ++ [t]) (v::xs) h = g := by
  have sx := (List.pairwise_cons.mp s).2
  have sy := (List.pairwise_append.mp
    (show ((v::xs) ++ [t]).Pairwise (· < ·) from s)).1
  have len : (xs ++ [t]).length = (v::xs).length := by simp
  rw [theta_iff s vg pg]
  constructor
  · rintro rfl
    exact (transport_spec sx sy len vg pg).2.2.2.2
  · rintro rfl
    exact (reverse_spec sx sy len vh ph).2.2.2

end P32.Correction
