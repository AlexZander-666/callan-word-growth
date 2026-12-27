import Step
import Shift
import PsiStandard
import Signature
import Weight

namespace P32.Result
open Forest Tree Word Bijection Position Signature

def key : Word.Key → Forest.Key
  | .E => .leaf
  | .segment a j => .block a j

theorem key_inj {a b} (eq : key a = key b) : a = b := by
  cases a <;> cases b <;> simp [key] at * <;> simp_all

theorem key_onto (e : Forest.Key) : ∃ k, key k = e := by
  cases e with
  | leaf => exact ⟨.E,rfl⟩
  | block a j => exact ⟨.segment a j,rfl⟩

variable {w v : List Nat} {n m : Nat} {f g : Forest} {e : Word.Key}

theorem len (p : Corresponds n w f) : w.length = n := by
  simpa using p.2.length_eq

theorem legal_iff (p : Corresponds n w f) :
    legal w e = true ↔ (key e).legal f.length := by
  have he := p.1.spec.count
  simp only [child,relabel_length] at he
  cases e with
  | E => simp [legal,key,Forest.Key.legal]
  | segment a j => simp only [legal,key,Forest.Key.legal,he,decide_eq_true_eq]; omega

theorem valid_word (p : Corresponds n w f) : admissible w = true :=
  (admissible_iff _).mpr ⟨by rw [len p]; exact p.2,p.1.good.ok⟩

theorem valid_tree (p : Corresponds n w f) : Callan n f := by
  obtain ⟨g,_,cg,un⟩ := standard_forward p.2 p.1.good.ok
  exact un f p ▸ cg

theorem rep (p : Corresponds n w f) (ne : w ≠ [])
    (d : Describes w (relabel Nat.succ f)) : Represents w (relabel Nat.succ f) := by
  obtain ⟨_,_,vf,_,count,lf,_⟩ := p.1.sorted_spec ne
  refine ⟨ne,vf,?_,?_,count,d.coords,d.onto,d.inj⟩
  · intro x
    rw [labels_relabel,List.mem_map,len p]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have := ((valid_tree p).alphabet y).mp hy
      omega
    · intro h
      exact ⟨x-1, ((valid_tree p).alphabet _).mpr (by omega),by omega⟩
  · intro x
    rw [lf,mem_tops,len p,or_comm]

theorem accepted_len (h : accepts w e v = true) : v.length = w.length+1 := by
  have q := h
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨⟨⟨⟨hw,_⟩,_⟩,_⟩,hdata⟩ := q
  cases e with
  | E =>
    have perm := (insertE_spec w _ ((admissible_iff w).mp hw).1).1
    simp only [Bool.and_eq_true,beq_iff_eq] at hdata
    rw [← hdata.1]
    simpa using perm.length_eq
  | segment a j =>
    simp only [Bool.and_eq_true,List.isPerm_iff] at hdata
    simpa using hdata.1.1.1.length_eq

theorem leaf_image (p : Corresponds n w f) :
    Corresponds (n+1) (insertE w) (growOne .leaf f) := by
  obtain ⟨perm,ok,_⟩ := insertE_spec w n p.2
  have hh := leaf_conjugacy p.1 (standard_word perm (ok.mpr p.1.good.ok))
  refine ⟨?_,perm⟩
  simpa only [growOne,grow,relabel] using hh

theorem relabel_inj {f g : Forest} (eq : relabel Nat.succ f = relabel Nat.succ g) : f = g := by
  have h := congrArg (relabel Nat.pred) eq
  rw [relabel_inverse_on (by simp),relabel_inverse_on (by simp)] at h
  exact h

theorem edge_iff (p : Corresponds n w f) (q : Corresponds (n+1) v g)
    (dw : Describes w (relabel Nat.succ f)) (dv : Describes v (relabel Nat.succ g)) :
    accepts w e v = true ↔ (key e).legal f.length ∧ g = growOne (key e) f := by
  cases e with
  | E =>
    have pe := leaf_image p
    constructor
    · intro h
      simp only [accepts,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨_,_,_,un⟩ := standard_forward q.2 q.1.good.ok
      have eq := h.2.1
      subst v
      exact ⟨trivial,(un _ q).trans (un _ pe).symm⟩
    · rintro ⟨_,hg⟩
      have eq := pe.1.inverse_unique q.1 (by rw [hg]; rfl)
      rw [← eq]
      exact accepts_insertE _ (valid_word p)
  | segment a j =>
    by_cases h : w = []
    · subst w
      have hf := (valid_tree p)
      have hz := len p
      simp at hz
      subst n
      have fz := hf.empty
      subst f
      simp [no_segment_empty,key,Forest.Key.legal]
      omega
    have nv : v ≠ [] := by intro he; have := len q; simp [he] at this
    rw [accepts_iff_grow (rep p h dw) (rep q nv dv) (valid_word p) (valid_word q),relabel_length]
    refine and_congr_right fun hk => ?_
    have e1 := relabel_grow (φ:=Nat.succ) (f:=relabel Nat.succ f) 1
      (k:=.block a j) (by rw [relabel_length]; exact hk)
    rw [← e1]
    exact ⟨fun hh => relabel_inj hh,fun hh => congrArg (relabel Nat.succ) hh⟩

theorem position {t : Nat} {b : Tree} (psi : Psi t w b) : Describes w (child b) := by
  induction psi with
  | empty => exact describes_empty
  | step good least l r ihl ihr =>
    have mt := turn_matches r.good r.spec
    exact describes_step good least l.spec r.spec ihl ihr mt
      (weightSum_turn r.good r.spec (turn_spec r.good r.spec).1 ihr mt)

theorem exact_edge (p : Corresponds n w f) (q : Corresponds (n+1) v g) :
    accepts w e v = true ↔ (key e).legal f.length ∧ g = growOne (key e) f :=
  edge_iff p q (position p.1) (position q.1)

theorem next_exists (p : Corresponds n w f) (leg : legal w e = true) :
    ∃ v, Corresponds (n+1) v (growOne (key e) f) ∧ accepts w e v = true := by
  have hk := (legal_iff p).mp leg
  obtain ⟨v,q,_,_⟩ := standard_inverse ((valid_tree p).grow hk)
  exact ⟨v,q,(exact_edge p q).mpr ⟨hk,rfl⟩⟩

theorem next_unique (hw : accepts w e v = true) {v' : List Nat} (hw' : accepts w e v' = true) :
    v = v' := by
  obtain ⟨⟨perm,ok⟩,⟨pv,ov⟩,_⟩ := accepted_valid hw
  obtain ⟨_,⟨pv',ov'⟩,_⟩ := accepted_valid hw'
  obtain ⟨f,p,_,_⟩ := standard_forward perm ok
  rw [accepted_len hw] at pv
  rw [accepted_len hw'] at pv'
  obtain ⟨g,q,_,_⟩ := standard_forward pv ov
  obtain ⟨g',q',_,_⟩ := standard_forward pv' ov'
  have eq := ((exact_edge p q).mp hw).2.trans ((exact_edge p q').mp hw').2.symm
  exact q.1.inverse_unique q'.1 (by rw [eq])

theorem previous_exists (q : Corresponds (n+1) v g) :
    ∃ w e, accepts w e v = true := by
  obtain ⟨cf,hk,hg⟩ := (valid_tree q).recover
  obtain ⟨w,p,_,_⟩ := standard_inverse cf
  obtain ⟨e,he⟩ := key_onto (recoverOne g).2
  exact ⟨w,e,(exact_edge p q).mpr (by rw [he];exact ⟨hk,hg.symm⟩)⟩

theorem previous_unique (h : accepts w e v = true) {w' : List Nat} {e' : Word.Key}
    (h' : accepts w' e' v = true) : (w,e) = (w',e') := by
  obtain ⟨⟨pw,ow⟩,⟨pv,ov⟩,_⟩ := accepted_valid h
  obtain ⟨⟨pw',ow'⟩,_⟩ := accepted_valid h'
  have he := accepted_len h
  have he' := accepted_len h'
  rw [he] at pv
  rw [show w'.length = w.length by omega] at pw'
  obtain ⟨f,p,cf,_⟩ := standard_forward pw ow
  obtain ⟨f',p',cf',_⟩ := standard_forward pw' ow'
  obtain ⟨g,q,_,_⟩ := standard_forward pv ov
  obtain ⟨hk,hg⟩ := (exact_edge p q).mp h
  obtain ⟨hk',hg'⟩ := (exact_edge p' q).mp h'
  obtain ⟨ef,ek⟩ := growOne_injective cf.valid cf.positive hk cf'.valid cf'.positive hk'
    (hg.symm.trans hg')
  exact Prod.ext (p.1.inverse_unique p'.1 (by rw [ef])) (key_inj ek)


theorem forward_exact : forward w e = some v ↔ accepts w e v = true := by
  refine ⟨forward_sound,fun h => ?_⟩
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ((forward_iff _ _).mpr ⟨v,h⟩)
  rw [hu,next_unique (forward_sound hu) h]

theorem inverse_exact : inverse v = some (w,e) ↔ accepts w e v = true := by
  refine ⟨inverse_sound,fun h => ?_⟩
  obtain ⟨⟨u,k⟩,hu⟩ := Option.isSome_iff_exists.mp ((inverse_iff _).mpr ⟨w,e,h⟩)
  rw [hu,previous_unique (inverse_sound hu) h]

theorem conjugacy (p : Corresponds n w f) (q : Corresponds (n+1) v g) :
    forward w e = some v ↔ (key e).legal f.length ∧ g = growOne (key e) f := by
  rw [forward_exact,exact_edge p q]

theorem direct_growth (pw : w.Perm (List.range' 1 n)) (ok : ¬ Bad w) (le : legal w e = true) :
    ∃ v, v.Perm (List.range' 1 (n+1)) ∧ ¬ Bad v ∧ forward w e = some v ∧
      inverse v = some (w,e) ∧
      (∀ f, Corresponds n w f → Corresponds (n+1) v (growOne (key e) f)) ∧
      ∀ v', accepts w e v' = true → v' = v := by
  obtain ⟨f,p,_,un⟩ := standard_forward pw ok
  obtain ⟨v,q,h⟩ := next_exists p le
  exact ⟨v,q.2,q.1.good.ok,forward_exact.mpr h,inverse_exact.mpr h,
    fun g pg => by rw [un g pg];exact q,fun _ h' => next_unique h' h⟩

theorem direct_parent (pv : v.Perm (List.range' 1 (n+1))) (ok : ¬ Bad v) :
    ∃ w e, w.Perm (List.range' 1 n) ∧ ¬ Bad w ∧ legal w e = true ∧
      inverse v = some (w,e) ∧ forward w e = some v ∧
      ∀ w' e', accepts w' e' v = true → (w',e') = (w,e) := by
  obtain ⟨g,q,_,_⟩ := standard_forward pv ok
  obtain ⟨w,e,h⟩ := previous_exists q
  obtain ⟨⟨pw,ow⟩,_,hk,_⟩ := accepted_valid h
  rw [Nat.succ.inj ((accepted_len h).symm.trans (len q))] at pw
  exact ⟨w,e,pw,ow,(mem_keys _ _).mp hk,inverse_exact.mpr h,forward_exact.mpr h,
    fun _ _ h' => previous_unique h' h⟩

theorem empty_cases : inverse [] = none ∧ keys [] = [.E] ∧ forward [] .E = some [1] := by
  decide
end P32.Result
