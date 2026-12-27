import Parent
import Records

/- B(W) includes the root labelled by the least letter. For W=[] it is the sentinel.
All forests below omit their virtual root. -/
namespace P32.Bijection
open Forest Tree Correction

def ord (w : List Nat) := w.mergeSort (fun x y ↦ decide (x ≤ y))

theorem ord_perm (w : List Nat) : (ord w).Perm w := List.mergeSort_perm _ _

theorem ord_sorted {w : List Nat} (h : w.Nodup) : (ord w).Pairwise (· < ·) := by
  have p : (ord w).Pairwise (· ≤ ·) := by
    have e := List.pairwise_mergeSort (le := fun x y : Nat ↦ decide (x ≤ y))
      (by simp; omega) (by simp; omega) w
    simpa [ord] using e
  exact (p.and ((ord_perm w).symm.nodup h)).imp fun hh ↦ Nat.lt_of_le_of_ne hh.1 hh.2

theorem ord_eq {w xs : List Nat} (h : w.Nodup) (s : xs.Pairwise (· < ·))
    (p : xs.Perm w) : ord w = xs :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hx hy ↦ by omega) (ord_sorted h) s
    ((ord_perm w).trans p.symm)

def src (t : Nat) : List Nat → List Nat
  | [] => []
  | _::xs => xs ++ [t]

def child : Tree → Forest
  | node _ f => f

def turn (t : Nat) (w : List Nat) (b : Tree) :=
  transport (src t (ord w)) (ord w) (child b)

structure Good (t : Nat) (w : List Nat) : Prop where
  nd : w.Nodup
  lt : ∀ x ∈ w, x < t
  ok : ¬ Bad w

inductive Psi (t : Nat) : List Nat → Tree → Prop where
  | empty : Psi t [] (node t [])
  | step {u v : List Nat} {m : Nat} {a b : Tree}
      (valid : Good t (u ++ [m] ++ v)) (least : ∀ x ∈ u ++ v, m < x)
      (l : Psi t u a) (r : Psi t v b) :
      Psi t (u ++ [m] ++ v) (node m (turn t v b ++ [a]))

structure BSpec (t : Nat) (w : List Nat) (b : Tree) : Prop where
  valid : Valid [b]
  perm : (labels [b]).Perm (w ++ [t])
  leaf : ∀ z, z ∈ leaves [b] ↔ z = t ∨ Top w z
  parent : rightParent [b] = w.head?
  count : (child b).length = k w

structure CSpec (w : List Nat) (f : Forest) : Prop where
  valid : Valid f
  perm : (labels f).Perm w
  leaf : ∀ z, z ∈ leaves f ↔ w.head? = some z ∨ Top w z
  count : f.length = k w

theorem Good.empty (t : Nat) : Good t [] := by
  refine ⟨by simp, by simp, ?_⟩
  rintro ⟨l,b,c,r,x,y,z,q,h,_⟩
  simp at h

theorem Psi.good {t w b} (h : Psi t w b) : Good t w := by
  cases h with
  | empty => exact Good.empty _
  | step v _ _ _ => exact v

theorem Good.sorted {t w} (v : Good t w) : (ord w ++ [t]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨ord_sorted v.nd, by simp, ?_⟩
  intro a ha b hb
  obtain rfl := List.mem_singleton.mp hb
  exact v.lt a ((ord_perm _).mem_iff.mp ha)

theorem Good.split {t u v m} (hw : Good t (u ++ [m] ++ v))
    (lo : ∀ x ∈ u ++ v, m < x) :
    Good t u ∧ Good t v ∧ ∀ y, Top u y → ∀ z ∈ v, z < y := by
  obtain ⟨hu,hv,cross⟩ := (split_iff_strict u v m lo hw.nd).mp hw.ok
  obtain ⟨h,hv',_⟩ := List.nodup_append.mp hw.nd
  exact ⟨⟨(List.nodup_append.mp h).1,fun x hx ↦ hw.lt x (by simp [hx]),hu⟩,
    ⟨hv',fun x hx ↦ hw.lt x (by simp [hx]),hv⟩,cross⟩

theorem valid_node_iff (p : Nat) (f : Forest) :
    Valid [node p f] ↔ above p f ∧ Valid f := by
  have he : (∀ x ∈ contents f, p < x.1) ↔ above p f := by
    constructor
    · intro h x hx
      obtain ⟨q,hq,eq⟩ := List.mem_map.mp hx
      exact eq ▸ h q hq
    · exact fun h x hx ↦ h x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)
  constructor
  · rintro ⟨inc,nd,ord⟩
    rw [Increasing,he] at inc
    have nil : labels [] = [] := by simp [labels,contents]
    rw [labels_cons,nil,List.append_nil,List.nodup_cons] at nd
    refine ⟨inc.1, inc.2.1, nd.2, ?_⟩
    by_cases h : f = []
    · simp [h, leaves, contents]
    · rw [leaves_cons,if_neg h] at ord
      exact (List.pairwise_append.mp ord).1
  · rintro ⟨hi,hf⟩
    constructor
    · rw [Increasing,he]
      exact ⟨hi, hf.inc, by simp [Increasing]⟩
    · rw [labels_cons, List.nodup_cons]
      have ne : p ∉ labels f := fun h ↦ Nat.lt_irrefl p (hi p h)
      have nil : labels [] = [] := by simp [labels,contents]
      rw [nil,List.append_nil]
      exact ⟨ne,hf.distinct⟩
    · have nil : leaves [] = [] := by simp [leaves,contents]
      rw [leaves_cons,nil,List.append_nil]
      split
      · simp
      · exact hf.ordered

theorem labels_node (p : Nat) (f : Forest) : labels [node p f] = p :: labels f := by
  rw [labels_cons]; simp [labels,contents]

theorem leaf_label {f : Forest} {x : Nat} (h : x ∈ leaves f) : x ∈ labels f :=
  (mem_labels _ _).mpr ⟨0,(mem_leaves _ _).mp h⟩

theorem valid_empty : Valid [] := by
  constructor <;> simp [Increasing,labels,leaves,contents]

theorem spec_empty (t : Nat) : BSpec t [] (node t []) := by
  refine ⟨(valid_node_iff _ _).mpr ⟨by simp [above,labels,contents],valid_empty⟩,?_,?_,?_,?_⟩
  · simp [labels,contents]
  · intro z
    have h : ¬ Top [] z := by intro h; simpa using h.mem
    simp [h,leaves,contents]
  · simp [rightParent]
  · simp [child,k]

theorem nonempty_node {p t : Nat} {w : List Nat} {f : Forest}
    (v : Good t w) (h : BSpec t w (node p f)) (ne : w ≠ []) :
    ∃ xs, ord w = p :: xs ∧ (labels f).Perm (xs ++ [t]) ∧ f ≠ [] ∧
      w.head? = some ((rightParent f).getD p) := by
  have perm := h.perm
  rw [labels_node] at perm
  have hx := (ord_perm w).append_right [t]
  have full := perm.trans hx.symm
  have hi := ((valid_node_iff _ _).mp h.valid).1
  have so := v.sorted
  have hn : ord w ≠ [] := by
    intro he
    have pe := ord_perm w
    rw [he] at pe
    simp [ne] at pe
  cases e : ord w with
  | nil => exact (hn e).elim
  | cons q xs =>
    rw [e,List.cons_append] at full so
    have lo := (List.pairwise_cons.mp so).1
    have heq : p = q := by
      have hp := full.mem_iff.mp (List.mem_cons_self (a := p))
      have hq := full.mem_iff.mpr (List.mem_cons_self (a := q))
      rcases List.mem_cons.mp hp with a | b
      · exact a
      rcases List.mem_cons.mp hq with c | d
      · exact c.symm
      exact (Nat.lt_asymm (lo p b) (hi q d)).elim
    subst q
    have tail := full.cons_inv
    have nf : f ≠ [] := by
      intro hf
      simp [hf,labels,contents] at tail
    refine ⟨xs,rfl,tail,nf,?_⟩
    rw [← h.parent]
    cases f with
    | nil => exact (nf rfl).elim
    | cons a f => rw [rightParent]

theorem turn_spec {t w b} (v : Good t w) (h : BSpec t w b) :
    CSpec w (turn t w b) ∧
      reverseTransport (src t (ord w)) (ord w) (turn t w b) = child b := by
  cases b with
  | node p f =>
    by_cases he : w = []
    · subst w
      have pp := h.perm
      rw [labels_node] at pp
      have nil : f = [] := by
        cases f with
        | nil => rfl
        | cons x f => cases x; simp [labels_cons] at pp
      subst f
      have e : ord [] = [] := by simp [ord]
      have ee : turn t [] (node p []) = [] := by
        simp [turn,e,src,transport,decode]
      rw [ee,e]
      refine ⟨⟨valid_empty,by simp [labels,contents],?_,by simp [k]⟩,?_⟩
      · intro z
        have ht : ¬ Top [] z := by intro h; simpa using h.mem
        simp [ht,leaves,contents]
      · simp [reverseTransport,src,decode,child]
    obtain ⟨xs,e,perm,nf,hd⟩ := nonempty_node v h he
    have s := v.sorted
    rw [e,List.cons_append] at s
    have sy := ord_sorted v.nd
    have pp := ord_perm w
    rw [e] at sy pp
    have vf := ((valid_node_iff _ _).mp h.valid).2
    obtain ⟨len,vt,pt,_,back⟩ :=
      transport_spec (List.pairwise_cons.mp s).2 sy (by simp) vf perm
    unfold turn
    rw [e,src,child]
    refine ⟨⟨vt,pt.trans pp,?_,len.trans h.count⟩,back⟩
    intro z
    by_cases hz : z = t
    · subst z
      have nt : t ∉ w := fun h ↦ Nat.lt_irrefl _ (v.lt t h)
      have na : t ∉ leaves (transport (xs ++ [t]) (p :: xs) f) :=
        fun h ↦ nt ((pt.trans pp).mem_iff.mp (leaf_label h))
      have nb : w.head? ≠ some t := by
        intro ha
        obtain ⟨ys,heq⟩ := List.head?_eq_some_iff.mp ha
        exact nt (by rw [heq]; simp)
      have nc : ¬ Top w t := fun hx ↦ nt hx.mem
      simp [na,nb,nc]
    · have leaf := h.leaf z
      have nil : leaves [] = [] := by simp [leaves,contents]
      rw [leaves_cons,if_neg nf,nil,List.append_nil] at leaf
      rw [leaves_transport s vf perm z hz,hd,leaf]
      simp [hz,eq_comm]

end P32.Bijection
