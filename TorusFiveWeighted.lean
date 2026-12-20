import TorusFiveSlants

/-! Two and three heavy cells on a line in the fourth digit. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i j k l c b s z : K}

theorem projected (h : G.Uniform c i b) (e : b=s*i+z) :
    G.mass c i ≤ ((G.internal c s z).col i).card := by
  rw [← G.batch_card]
  apply card_le_card
  intro t ht
  obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
  have q : G.val i k=c := (mem_filter.mp hk).2
  exact G.member_int (G.suffix q) ((h k q).trans e)

theorem weighted_pair {d : K} (ht : Valid T) (hs : s ∈ G.slants c) (ij : i ≠ j)
    (u : G.Uniform c i b) (v : G.Uniform c j d)
    (e : d-b=s*(j-i)) : G.mass c i+G.mass c j ≤ 5 := by
  obtain ⟨sn,y,r,yt,hy,eq⟩ := G.slant.mp hs
  let t := b-s*i
  obtain ⟨S,ub,yes⟩ := G.outer_bound ht yt hy sn eq t
  have sub (p a : K) (hp : G.Uniform c p a) (q : a=s*p+t) : G.batch c p ⊆ S := by
    intro w hw
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
    have tmp : G.val p l=c := (mem_filter.mp hl).2
    exact yes p l _ (G.suffix tmp) ((hp l tmp).trans q)
  have incl := union_subset (sub i b u (by unfold t;ring)) (sub j d v (by unfold t;linear_combination e))
  have p := (card_le_card incl).trans ub
  rwa [card_union_of_disjoint (G.batch_disjoint ij c),G.batch_card,G.batch_card] at p

theorem weighted_three (ht : Valid T) (sn : s ≠ 0) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (p : 0 < G.mass c i) (q : 0 < G.mass c j) (r : 0 < G.mass c k)
    (u : G.Uniform c i (s*i+z)) (v : G.Uniform c j (s*j+z)) (w : G.Uniform c k (s*k+z)) :
    G.mass c i+G.mass c j+G.mass c k ≤ 6 := by
  let V := G.internal c s z
  let m := fun a => (V.col a).card
  have h : G.mass c i ≤ m i := G.projected u rfl
  have e : G.mass c j ≤ m j := G.projected v rfl
  have f : G.mass c k ≤ m k := G.projected w rfl
  obtain ⟨x,hx⟩ := card_pos.mp (p.trans_le h)
  obtain ⟨y,hy⟩ := card_pos.mp (q.trans_le e)
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  have rules : Rules m := V.rules ht (Or.inl ⟨show 0<1 by decide,fun t => sn
    ((ZMod.natCast_zmod_val s).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr t))⟩)
    hx hy (by rw [ex,ey];exact ij)
  have := rules.three i j k ij ik jk (by omega) (by omega) (by omega)
  omega

#print axioms weighted_pair
#print axioms weighted_three
end Torus.Five.Profile.Band
