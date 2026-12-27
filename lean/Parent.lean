import Transport
namespace P32.Correction
open Forest Tree Entry

/-- Label of the parent of the rightmost leaf, with none for the virtual root. -/
def rightParent : Forest → Option Nat
  | [] => none
  | node _ [] :: [] => none
  | node x (h::t) :: [] => some ((rightParent (h::t)).getD x)
  | _ :: h :: t => rightParent (h::t)

theorem parent_append (a : Forest) {b : Forest} (ne : b ≠ []) :
    rightParent (a ++ b) = rightParent b := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.cons_append]
    cases h : a ++ b with
    | nil => simp [ne] at h
    | cons y s => rw [rightParent,← h,ih]

theorem parent_step {x : Nat} {f g : Forest} {k : Forest.Key}
    (ins : Insertion x k f g) :
    rightParent g =
    if touchesLast (tag f.length k) then some ((rightParent f).getD x) else rightParent f := by
  obtain ⟨a,c,r,rfl,rfl,rfl,hl⟩ := ins
  rw [parent_append a (by simp)]
  cases c with
  | nil =>
    specialize hl rfl
    subst a
    cases r <;> simp [Key.ofSlot,tag,touchesLast,rightParent]
  | cons y s =>
    simp only [Key.ofSlot,List.length_cons,Nat.succ_ne_zero,↓reduceIte,tag,Nat.add_sub_cancel]
    simp only [List.length_append,List.length_cons]
    rw [show a.length + (s.length + 1) + r.length - a.length - (s.length + 1) = r.length by omega]
    cases r with
    | nil =>
      rw [List.append_nil,parent_append a (by simp),rightParent]
      simp [touchesLast]
    | cons h t =>
      rw [parent_append (a ++ y::s) (by simp),rightParent]
      simp [touchesLast]

theorem rightParent_rank {xs : List Nat} {f : Forest} (sort : xs.Pairwise (· < ·))
    (vf : Valid f) (perm : (labels f).Perm xs) (v : Nat) :
    (v::xs)[parent (encode xs f)]? = some ((rightParent f).getD v) := by
  induction xs generalizing f v with
  | nil =>
    cases f with
    | nil => simp [encode,rightParent,parent]
    | cons t f => cases t; simp [labels_cons] at perm
  | cons x xs ih =>
    obtain ⟨lo,so⟩ := List.pairwise_cons.mp sort
    have least : leastLabel x f := by
      refine ⟨perm.mem_iff.mpr (by simp),fun y hy => ?_⟩
      rcases List.mem_cons.mp (perm.mem_iff.mp hy) with rfl|h
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (lo _ h)
    obtain ⟨g,k,vg,hi,i⟩ := exists_insertion vf least
    have pg := ((perm_step i).symm.trans perm).cons_inv
    have recEq := ih so vg pg x
    have recV := ih so vg pg v
    have lg := (encode_spec so vg pg).1
    rw [encode,i.recover_eq hi,parent_step i]
    dsimp only
    cases ec : encode xs g with
    | nil =>
      rw [ec] at lg
      have hnil : labels g = [] := List.eq_nil_of_length_eq_zero (pg.length_eq.trans lg.symm)
      cases g with
      | nil =>
        cases k with
        | leaf => simp [parent,rightParent,touchesLast,tag]
        | block a j => have hh := i.spec.1; rw [Key.legal] at hh; simp at hh; omega
      | cons t g => cases t; simp [labels_cons] at hnil
    | cons h t =>
      rw [ec] at recEq recV
      rw [parent]
      cases hp : parent (h :: t) with
      | zero =>
        rw [hp] at recV
        cases ht : touchesLast (tag g.length k) with
        | false => simpa using recV
        | true =>
          rw [hp] at recEq
          simpa using recEq
      | succ n =>
        rw [hp] at recEq recV
        cases ht : touchesLast (tag g.length k) with
        | false => simpa using recV
        | true => simpa using recEq
end P32.Correction

namespace P32.Correction
open Forest

theorem selected_mark {xs : List Nat} {bs : List Bool} {n x : Nat}
    (len : xs.length = bs.length) (get : xs[n]? = some x) (z : Nat) :
    z ∈ selected xs (bs.set n true) ↔ z = x ∨ z ∈ selected xs bs := by
  induction xs generalizing bs n with
  | nil => simp at get
  | cons y ys ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      cases n with
      | zero =>
        simp at get
        subst x
        cases b <;> simp [selected]
      | succ n =>
        have ht := ih (Nat.succ.inj len) (show ys[n]? = some x by simpa using get)
        cases b <;> simp [selected,ht] <;> grind

theorem selected_append_last (ys : List Nat) (t : Nat) (bs : List Bool)
    (len : bs.length = ys.length + 1) :
    selected (ys ++ [t]) bs = selected ys bs.dropLast ++
      (if bs.getLast? = some true then [t] else []) := by
  induction ys generalizing bs with
  | nil =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
      cases b <;> simp [selected]
  | cons y ys ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have h := ih bs (Nat.succ.inj len)
      cases bs with
      | nil => simp at len
      | cons b' bs => cases b <;> simp [selected] at h ⊢ <;> exact h

theorem selected_same (ys : List Nat) (t : Nat) (bs : List Bool)
    (len : bs.length = ys.length) :
    selected (ys ++ [t]) bs = selected ys bs := by
  induction ys generalizing bs with
  | nil => obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero len; rfl
  | cons y ys ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have h := ih bs (Nat.succ.inj len)
      cases b <;> simp [selected,h]

theorem parent_lt (e : Entry) (t : Code) : parent (e::t) < (e::t).length := by
  induction t generalizing e with
  | nil => simp [parent]
  | cons f t ih =>
    have hh := ih f
    rw [parent]
    split <;> simp only [List.length_cons] at * <;> (try split) <;> omega
end P32.Correction

namespace P32.Correction
open Forest

theorem leaves_transport {xs : List Nat} {v t : Nat} {f : Forest}
    (s : (v :: (xs ++ [t])).Pairwise (· < ·))
    (vf : Valid f) (pf : (labels f).Perm (xs ++ [t])) (z : Nat) (hne : z ≠ t) :
    z ∈ leaves (transport (xs ++ [t]) (v::xs) f) ↔
      z = (rightParent f).getD v ∨ z ∈ leaves f := by
  have sx := (List.pairwise_cons.mp s).2
  rw [← List.cons_append] at s
  have sy := (List.pairwise_append.mp s).1
  obtain ⟨len,ok,_⟩ := encode_spec sx vf pf
  have eq : (xs ++ [t]).length = (v::xs).length := by simp
  have lo := (length_correct _).trans (len.trans eq)
  obtain ⟨_,vg,pg,b⟩ := decode_spec sy lo ((correct_fits _ _).mpr ok)
  have rank := rightParent_rank sx vf pf v
  unfold transport
  rw [leaves_selected sy vg pg,b,leaves_selected sx vf pf]
  cases ec : encode (xs ++ [t]) f with
  | nil => simp [ec] at len
  | cons e c =>
    rw [ec] at len ok rank
    have small : parent (e::c) < (v::xs).length := by rw [← eq,← len]; exact parent_lt e c
    rw [← List.cons_append,List.getElem?_append_left small] at rank
    have lc : (bits (e::c)).length = xs.length + 1 := by simpa [bits] using len
    rw [bits_correct e c _ ok, selected_mark (by simp [lc]) rank,
      selected_append_last xs t _ lc,List.mem_append]
    split <;> simp [hne,selected]
end P32.Correction
