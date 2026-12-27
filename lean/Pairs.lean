import Branch
import Marks
namespace P32.Correction
open Forest Entry

/-- A list of internal labels in increasing order, and exactly the degree
and left-root coordinates in that order. -/
def internal (xs : List Nat) (f : Forest) := xs.filter fun x => !(leaves f).contains x

def coords (f : Forest) (x : Nat) : Nat × Nat :=
  (((contents f).lookup x).getD 0,left x f)

theorem look {s : List (Nat × Nat)} {x d : Nat} (nd : (s.map Prod.fst).Nodup)
    (h : (x,d) ∈ s) : s.lookup x = some d := by
  induction s with
  | nil => simp at h
  | cons b s ih =>
    obtain ⟨a,j⟩ := b
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp h with eq|mem
    · rw [←eq]; simp
    · have ne : a ≠ x := fun e => nd.1 (e.symm ▸ List.mem_map.mpr ⟨(x,d),mem,rfl⟩)
      rw [List.lookup_cons,show (x == a) = false by simp [Ne.symm ne]]
      exact ih nd.2 mem

theorem coords_mem {f : Forest} {x d : Nat} (v : Valid f) (hd : (x,d) ∈ contents f) :
    coords f x = (d,left x f) := by
  have h := look v.distinct hd
  simp [coords,h]

theorem pair_order {xs : List Nat} {f : Forest} (sort : xs.Pairwise (· < ·))
    (vf : Valid f) (perm : (labels f).Perm xs) :
    pairs (encode xs f) = (internal xs f).map (coords f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lo,so⟩ := List.pairwise_cons.mp sort
    have least : leastLabel x f := by
      refine ⟨perm.mem_iff.mpr (by simp),fun y hy => ?_⟩
      rcases List.mem_cons.mp (perm.mem_iff.mp hy) with rfl|h
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (lo _ h)
    obtain ⟨g,k,vg,hi,i⟩ := exists_insertion vf least
    have pg := ((perm_step i).symm.trans perm).cons_inv
    have tailEq : internal xs f = internal xs g := by
      apply List.filter_congr
      intro y hy
      have ne := Nat.ne_of_gt (lo _ hy)
      simp [mem_leaves,i.contents_iff,ne]
    have same : (internal xs g).map (coords f) = (internal xs g).map (coords g) := by
      apply List.map_congr_left
      intro y hy
      have h := (List.mem_filter.mp hy).1
      obtain ⟨d,hg⟩ := (mem_labels _ _).mp (pg.mem_iff.mpr h)
      rw [coords_mem vf (i.contents_iff.mpr (.inl hg)),coords_mem vg hg,i.old_left (lo _ h)]
    have old := ih so vg pg
    rw [← same] at old
    have notLeaf : x ∉ leaves g := by
      intro hx
      exact Nat.lt_irrefl _ (hi _ ((mem_labels x g).mpr ⟨0,(mem_leaves _ _).mp hx⟩))
    rw [encode_edge xs i hi]
    obtain ⟨ll,lk,_⟩ := i.new_slot hi
    have hk := i.spec.1
    unfold internal at *
    rw [List.filter_cons,tailEq]
    cases k with
    | leaf => simp [tag,pairs,i.leaves_eq,old]
    | block a j =>
      rw [Key.legal] at hk
      have hcx : coords f x = (j,a-1) := by simp [coords,lk,ll,Key.width,Key.offset]
      simp [tag,pairs,i.leaves_eq,old,notLeaf,hcx,
        Nat.sub_add_cancel hk.2.1]


theorem internal_sorted {xs : List Nat} {f : Forest} (s : xs.Pairwise (· < ·)) :
    (internal xs f).Pairwise (· < ·) := s.filter _

theorem transport_coords {xs ys : List Nat} {f : Forest}
    (sx : xs.Pairwise (· < ·)) (sy : ys.Pairwise (· < ·)) (eq : xs.length = ys.length)
    (vf : Valid f) (pf : (labels f).Perm xs) :
    (internal ys (transport xs ys f)).map (coords (transport xs ys f)) =
      (internal xs f).map (coords f) := by
  obtain ⟨_,vg,pg,h,_⟩ := transport_spec sx sy eq vf pf
  rw [← pair_order sy vg pg,h,pair_order sx vf pf]

theorem update_coords {xs ys : List Nat} {f : Forest} {m p : Nat} {ns : List Nat}
    (sx : xs.Pairwise (· < ·)) (sy : ys.Pairwise (· < ·)) (eq : xs.length = ys.length)
    (vf : Valid f) (pf : (labels f).Perm xs)
    (sorted : (m::ns).Pairwise (· < ·)) (hp : p ∈ m::ns)
    (orig : internal xs f = ns) (adj : internal ys (transport xs ys f) = (m::ns).erase p)
    {b : Nat} (hb : b ∈ ns) :
    coords (transport xs ys f) (Marks.update (m::ns) p b) = coords f b := by
  have h := transport_coords sx sy eq vf pf
  rw [orig,adj,← Marks.update_map sorted hp,List.map_map] at h
  exact List.map_inj_left.mp h b hb


theorem internal_erase {xs : List Nat} {m t : Nat} {f : Forest}
    (s : (m::(xs ++ [t])).Pairwise (· < ·)) (vf : Valid f) (pf : (labels f).Perm (xs ++ [t]))
    (ht : t ∈ leaves f) :
    internal (m::xs) (transport (xs ++ [t]) (m::xs) f) =
      (m :: internal (xs ++ [t]) f).erase ((rightParent f).getD m) := by
  have sx := (List.pairwise_cons.mp s).2
  have sn := s
  rw [← List.cons_append] at sn
  obtain ⟨sy,_,hlt⟩ := List.pairwise_append.mp sn
  have leftS := internal_sorted (f := transport (xs ++ [t]) (m::xs) f) sy
  have rightS : (m :: internal (xs ++ [t]) f).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun y hy => (List.pairwise_cons.mp s).1 y (List.mem_filter.mp hy).1,
      internal_sorted sx⟩
  have nd : (m:: internal (xs ++ [t]) f).Nodup := rightS.imp (fun h => Nat.ne_of_lt h)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ ha hb => by omega) leftS (rightS.erase _)
  apply (List.perm_ext_iff_of_nodup (leftS.imp (fun h => Nat.ne_of_lt h)) (nd.erase _)).mpr
  intro z
  rw [nd.mem_erase_iff]
  have nm : m ∉ leaves f := by
    intro hh
    exact Nat.lt_irrefl m ((List.pairwise_cons.mp s).1 m
      (pf.mem_iff.mp ((mem_labels m f).mpr ⟨_,(mem_leaves _ _).mp hh⟩)))
  by_cases h : z = t
  · subst z
    have nt : t ∉ m::xs := fun hh => Nat.lt_irrefl _ (hlt t hh t (by simp))
    simp [internal,nt,ht] at *
    grind
  · simp [internal,leaves_transport s vf pf z h,h]
    grind

end P32.Correction
