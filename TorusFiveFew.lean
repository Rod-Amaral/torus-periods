import TorusFiveUnused

/-! A widely visible value shared between blocks can have at most
    two triple cells, and a four-cell must be its only large cell. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

theorem shared_limit (ht : Valid T) (w : ∀ i, ∃ l, G.val i l ≠ c)
    (wide : 4 ≤ (G.slants c).card)
    (shared : ∀ b, ∃ s, G.supplied c b s) :
    (G.triples c).card ≤ 2 ∧ (G.quads c).card ≤ 1 := by
  let S := G.triples c
  have sub := card_le_card (G.nested c)
  change S.card ≤ 2 ∧ _
  by_cases small : S.card ≤ 1
  · exact ⟨small.trans (by decide),sub.trans small⟩
  have size (i) (hi : i ∈ S) : 3 ≤ G.mass c i := G.triple.mp hi
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (lt_of_not_ge small)
  obtain ⟨b,hb⟩ := G.same_fourth ht w size (by omega) ⟨i,hi⟩
  obtain ⟨s,src⟩ := shared b
  have num (j) (hj : j ∈ S) : 6 ≤ G.mass c j+(G.slants c).card := by have := size j hj;omega
  obtain ⟨R,hr⟩ := G.late_stack ht hb (fun u hu => (by decide : 0<3).trans_le (size u hu)) num
  have large (j) (hj : j ∈ S) : 3 ≤ (R.row j).card := by
    rw [hr j hj,G.batch_card];exact size j hj
  have near (u v) (hu : u ∈ S) (hv : v ∈ S) (uv : u ≠ v) :
      sec R.c u v ≠ s ∧ sec R.c u v ∈ G.room c u :=
    ⟨G.unused ht src (hb u hu) (hb v hv) (hr u hu) (hr v hv)
      (size u hu) (size v hv) uv (by omega),
    G.in_room (hr u hu) uv.symm ((by decide : 0<3).trans_le (large v hv))⟩
  have limit (u) (hu : u ∈ S) := G.room_limits ht (hb u hu) (size u hu) (num u hu)
  constructor
  · by_contra! h
    obtain ⟨u,hu,v,hv,r,hr,uv,ur,vr⟩ := Slice.get_three S h
    obtain ⟨ne1,m1⟩ := near u v hu hv uv
    obtain ⟨ne2,m2⟩ := near u r hu hr ur
    have ne := R.angle ht (large u hu) (large v hv) (large r hr) uv.symm ur.symm vr
    have incl : ({sec R.c u v,sec R.c u r,s} : Finset K) ⊆ G.room c u :=
      insert_subset m1 (insert_subset m2 (singleton_subset_iff.mpr (G.reserved src (hb u hu))))
    have ub := (card_le_card incl).trans (limit u hu).1
    rw [card_insert_of_notMem (by simp [ne,ne1]),card_pair ne2] at ub
    omega
  by_contra! h
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
  have a := G.nested c hu
  obtain ⟨ne,m⟩ := near u v a (G.nested c hv) uv
  exact ne (card_le_one.mp ((limit u a).2 (G.quad.mp hu)) _ m _ (G.reserved src (hb u a)))

#print axioms shared_limit
end Torus.Five.Profile.Band
