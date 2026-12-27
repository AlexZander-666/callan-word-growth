import PsiChecks

namespace P32.Bijection
open Forest Tree Correction

theorem decode_map {xs c n} (φ : Nat → Nat) (s : xs.Pairwise (· < ·))
    (len : c.length = xs.length) (ok : fits c n) :
    decode (xs.map φ) c = relabel φ (decode xs c) := by
  induction xs generalizing c n with
  | nil => cases c <;> simp [decode,relabel]
  | cons x xs ih =>
    cases c with
    | nil => simp at len
    | cons e c =>
      have aux : ∃ k, fits c k ∧ (key e).legal k := by
        cases e with
        | leaf =>
          obtain ⟨k,_,hk⟩ := ok
          exact ⟨k,hk,trivial⟩
        | block a d r =>
          rw [fits] at ok
          refine ⟨_,ok.2,?_⟩
          simp only [key,Key.legal]
          omega
      obtain ⟨k,hk,legal⟩ := aux
      have so := (List.pairwise_cons.mp s).2
      have lg := (decode_spec so (Nat.succ.inj len) hk).1
      rw [List.map_cons,decode,decode,ih so (Nat.succ.inj len) hk,
        relabel_grow x (by rw [lg]; exact legal)]

theorem order_map {xs ys : List Nat}
    (sx : xs.Pairwise (· < ·)) (sy : ys.Pairwise (· < ·)) (eq : xs.length = ys.length) :
    ∃ φ : Nat → Nat, xs.map φ = ys ∧ ∀ x ∈ xs, ∀ y ∈ xs, x < y → φ x < φ y := by
  induction xs generalizing ys with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero eq.symm
    exact ⟨id,by simp [e],by simp⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      obtain ⟨lx,sx⟩ := List.pairwise_cons.mp sx
      obtain ⟨ly,sy⟩ := List.pairwise_cons.mp sy
      obtain ⟨ψ,pe,strict⟩ := ih sx sy (Nat.succ.inj eq)
      let φ := fun z ↦ if z = x then y else ψ z
      have own : φ x = y := by simp [φ]
      have rest : ∀ z ∈ xs, φ z = ψ z :=
        fun z hz ↦ if_neg (Nat.ne_of_gt (lx z hz))
      refine ⟨φ,?_,?_⟩
      · rw [List.map_cons,own,List.map_congr_left rest,pe]
      intro a ha b hb lt
      rcases List.mem_cons.mp hb with rfl|hb2
      · rcases List.mem_cons.mp ha with rfl|ha
        · omega
        · have := lx a ha; omega
      rw [rest b hb2]
      rcases List.mem_cons.mp ha with rfl|ha
      · rw [own]
        exact ly _ (by rw [←pe]; exact List.mem_map_of_mem hb2)
      · rw [rest a ha]; exact strict a ha b hb2 lt

/-- Reassignment with correction omitted truly preserves the whole ordered shape.
On the original labels the map is the unique increasing rank-to-rank replacement. -/
theorem Psi.plain_relabel {t w b} (h : Psi t w b) :
    ∃ φ, (src t (ord w)).map φ = ord w ∧ StrictOn φ (child b) ∧
      plainTurn t w b = relabel φ (child b) := by
  have spec : Valid (child b) ∧ (labels (child b)).Perm (src t (ord w)) := by
    cases b with
    | node p f =>
      have s := Image.spec (show Image t w f from ⟨p,h⟩)
      exact ⟨s.1,s.2.1⟩
  obtain ⟨s,e⟩ := src_sorted h.good
  obtain ⟨φ,pe,inc⟩ := order_map s (ord_sorted h.good.nd) e
  obtain ⟨len,hc,back⟩ := encode_spec s spec.1 spec.2
  refine ⟨φ,pe,fun x hx y hy ↦ inc x (spec.2.mem_iff.mp hx) y (spec.2.mem_iff.mp hy),?_⟩
  have de := decode_map φ s len hc
  rw [pe,back] at de
  exact de

/-- Correct inside the source alphabet and then relabel in order. -/
theorem Psi.turn_relabel {t w b} (h : Psi t w b) :
    ∃ φ, (src t (ord w)).map φ = ord w ∧
      (∀ x ∈ src t (ord w), ∀ y ∈ src t (ord w), x < y → φ x < φ y) ∧
      turn t w b = relabel φ (transport (src t (ord w)) (src t (ord w)) (child b)) := by
  have spec : Valid (child b) ∧ (labels (child b)).Perm (src t (ord w)) := by
    cases b with
    | node p f =>
      have s := Image.spec (show Image t w f from ⟨p,h⟩)
      exact ⟨s.1,s.2.1⟩
  obtain ⟨s,e⟩ := src_sorted h.good
  obtain ⟨φ,pe,inc⟩ := order_map s (ord_sorted h.good.nd) e
  obtain ⟨len,hc,_⟩ := encode_spec s spec.1 spec.2
  refine ⟨φ,pe,inc,?_⟩
  have de := decode_map φ s ((length_correct _).trans len) ((correct_fits _ _).mpr hc)
  rw [pe] at de
  exact de

end P32.Bijection
