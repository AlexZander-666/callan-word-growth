import Growth
import Correction
namespace P32.Correction
open Entry Forest Tree

def key : Entry → Forest.Key
  | .leaf => .leaf
  | .block a d _ => .block (a+1) (d+1)

def tag (n : Nat) : Forest.Key → Entry
  | .leaf => .leaf
  | .block a j => .block (a-1) (j-1) (n-(a-1)-j)

def encode : List Nat → Forest → Code
  | [], _ => []
  | x :: xs, f =>
    let (p,k) := recover x f
    tag p.length k :: encode xs p

def decode : List Nat → Code → Forest
  | x :: xs, e :: c => grow x (key e) (decode xs c)
  | _, _ => []

theorem perm_step {m : Nat} {k : Forest.Key} {f g : Forest} (i : Insertion m k f g) :
    (labels g).Perm (m :: labels f) := by
  obtain ⟨a,c,r,rfl,rfl,_,_⟩ := i
  simp only [labels_append,labels_cons,List.append_assoc]
  exact List.perm_middle

theorem step_length {m : Nat} {k : Forest.Key} {f g : Forest} (i : Insertion m k f g) :
    g.length + k.width = f.length + 1 := by
  obtain ⟨a,c,r,rfl,rfl,rfl,_⟩ := i
  rw [Key.width_ofSlot]
  simp only [List.length_append,List.length_cons]
  omega

theorem encode_spec {xs : List Nat} {f : Forest} (sort : xs.Pairwise (· < ·))
    (vf : Valid f) (perm : (labels f).Perm xs) :
    (encode xs f).length = xs.length ∧ fits (encode xs f) f.length ∧
    decode xs (encode xs f) = f := by
  induction xs generalizing f with
  | nil =>
    cases f with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons t f => cases t; simp [labels_cons] at perm
  | cons x xs ih =>
    obtain ⟨lo,so⟩ := List.pairwise_cons.mp sort
    have least : leastLabel x f := by
      refine ⟨perm.mem_iff.mpr (by simp),fun y hy => ?_⟩
      rcases List.mem_cons.mp (perm.mem_iff.mp hy) with rfl|h
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (lo _ h)
    obtain ⟨g,k,vg,hi,i⟩ := exists_insertion vf least
    obtain ⟨len,ok,back⟩ := ih so vg ((perm_step i).symm.trans perm).cons_inv
    have hk := i.spec.1
    have sz := step_length i
    rw [encode,i.recover_eq hi]
    dsimp only
    refine ⟨by simp [len], ?_, ?_⟩
    · cases k with
      | leaf =>
        simp only [Key.width] at sz
        exact ⟨_,by omega,ok⟩
      | block a j =>
        rw [Key.legal] at hk
        simp only [Key.width] at sz
        simp only [tag,fits]
        refine ⟨by omega,?_⟩
        rw [show a - 1 + (j - 1 + 1) + (g.length - (a - 1) - j) = g.length by omega]
        exact ok
    · have ht : key (tag g.length k) = k := by
        cases k with
        | leaf => rfl
        | block a j =>
          rw [Key.legal] at hk
          simp only [tag,key,Key.block.injEq]
          omega
      rw [decode,ht,back,i.spec.2]

theorem decode_spec {xs : List Nat} {c : Code} {n : Nat} (sort : xs.Pairwise (· < ·))
    (len : c.length = xs.length) (ok : fits c n) :
    (decode xs c).length = n ∧ Valid (decode xs c) ∧
    (labels (decode xs c)).Perm xs ∧ encode xs (decode xs c) = c := by
  induction xs generalizing c n with
  | nil =>
    have eq := List.eq_nil_of_length_eq_zero len
    subst c
    exact ⟨Eq.symm ok, ⟨by simp [decode,Increasing],by simp [decode,labels,contents],
      by simp [decode,leaves,contents]⟩,by simp [decode,labels,contents],rfl⟩
  | cons x xs ih =>
    obtain ⟨lo,so⟩ := List.pairwise_cons.mp sort
    cases c with
    | nil => simp at len
    | cons e c =>
      have aux : ∃ k, fits c k ∧ (key e).legal k ∧ n + (key e).width = k + 1 ∧ tag k (key e) = e := by
        cases e with
        | leaf =>
          obtain ⟨k,h,hk⟩ := ok
          exact ⟨k,hk,trivial,by simp [key,Key.width,h],rfl⟩
        | block a d r =>
          rw [fits] at ok
          refine ⟨_,ok.2,?_,?_,?_⟩ <;> simp only [key,Key.legal,Key.width,tag,Entry.block.injEq] <;> omega
      obtain ⟨k,hk,legal,sz,tagEq⟩ := aux
      obtain ⟨lg,vg,pg,bg⟩ := ih so (Nat.succ.inj len) hk
      have hi : above x (decode xs c) := fun y hy => lo y (pg.mem_iff.mp hy)
      have i := grow_insertion x (show (key e).legal (decode xs c).length by rw [lg]; exact legal)
      rw [decode]
      refine ⟨?_,i.valid vg hi,(perm_step i).trans (pg.cons x),?_⟩
      · have := step_length i
        omega
      · rw [encode,i.recover_eq hi]
        dsimp only
        rw [lg,tagEq,bg]
end P32.Correction

namespace P32.Correction
open Forest

def transport (xs ys : List Nat) (f : Forest) : Forest :=
  decode ys (correct (encode xs f))

def reverseTransport (xs ys : List Nat) (g : Forest) : Forest :=
  decode xs (undo (encode ys g))

theorem transport_spec {xs ys : List Nat} {f : Forest}
    (sx : xs.Pairwise (· < ·)) (sy : ys.Pairwise (· < ·)) (eq : xs.length = ys.length)
    (vf : Valid f) (pf : (labels f).Perm xs) :
    (transport xs ys f).length = f.length ∧ Valid (transport xs ys f) ∧
    (labels (transport xs ys f)).Perm ys ∧
    pairs (encode ys (transport xs ys f)) = pairs (encode xs f) ∧
    reverseTransport xs ys (transport xs ys f) = f := by
  obtain ⟨len,ok,back⟩ := encode_spec sx vf pf
  have len' := (length_correct (encode xs f)).trans (len.trans eq)
  obtain ⟨l,v,p,b⟩ := decode_spec sy len' ((correct_fits _ _).mpr ok)
  unfold transport reverseTransport
  exact ⟨l,v,p,by rw [b,correct_pairs],by rw [b,undo_correct,back]⟩

theorem reverse_spec {xs ys : List Nat} {g : Forest}
    (sx : xs.Pairwise (· < ·)) (sy : ys.Pairwise (· < ·)) (eq : xs.length = ys.length)
    (vg : Valid g) (pg : (labels g).Perm ys) :
    (reverseTransport xs ys g).length = g.length ∧ Valid (reverseTransport xs ys g) ∧
    (labels (reverseTransport xs ys g)).Perm xs ∧
    transport xs ys (reverseTransport xs ys g) = g := by
  obtain ⟨len,ok,back⟩ := encode_spec sy vg pg
  have len' := length_correct (undo (encode ys g))
  rw [correct_undo] at len'
  have ok' := (correct_fits (undo (encode ys g)) g.length).mp
    (by rw [correct_undo]; exact ok)
  obtain ⟨l,v,p,b⟩ := decode_spec sx (len'.symm.trans (len.trans eq.symm)) ok'
  unfold reverseTransport transport
  exact ⟨l,v,p,by rw [b,correct_undo,back]⟩

/-- Recover the leaf labels, in order, from the section flags. -/
def selected : List Nat → List Bool → List Nat
  | x::xs, b::bs => if b then x :: selected xs bs else selected xs bs
  | _,_ => []

theorem leaves_selected {xs : List Nat} {f : Forest} (sort : xs.Pairwise (· < ·))
    (vf : Valid f) (perm : (labels f).Perm xs) :
    leaves f = selected xs (bits (encode xs f)) := by
  induction xs generalizing f with
  | nil =>
    cases f with
    | nil => simp [leaves,contents,selected]
    | cons t f => cases t; simp [labels_cons] at perm
  | cons x xs ih =>
    obtain ⟨lo,so⟩ := List.pairwise_cons.mp sort
    have least : leastLabel x f := by
      refine ⟨perm.mem_iff.mpr (by simp),fun y hy => ?_⟩
      rcases List.mem_cons.mp (perm.mem_iff.mp hy) with rfl|h
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (lo _ h)
    obtain ⟨g,k,vg,hi,i⟩ := exists_insertion vf least
    have old := ih so vg ((perm_step i).symm.trans perm).cons_inv
    rw [encode,i.recover_eq hi,i.leaves_eq]
    cases k <;> simp [selected,bits,tag,isLeaf] at old ⊢ <;> exact old

end P32.Correction
