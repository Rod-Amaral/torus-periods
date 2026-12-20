import TorusFiveActive

/-! When a full row is selected, all five positions belong to the same
    projected column. This lets us project the rows a second time. -/
namespace Torus.Five.Core
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {G : Core T} {R : K → Finset K} {s t : K}

structure FullLine (G : Core T) (R : K → Finset K) (s t : K) : Prop where
  ok : s ≠ 0 ∨ G.d=3
  line : ∀ i, G.B i = s*i+t
  full : ∀ i, ∀ j ∈ R i, 5 ≤ (G.cell i j).card

namespace FullLine
variable (p : FullLine G R s t) {i j k v z : K}

include p in
theorem large (h : j ∈ R i) (e : G.lane i s t j=v*i+z) :
    5 ≤ ((G.field s t v (rep z)).col i).card := by
  apply (p.full i j h).trans
  exact card_le_card (G.include_cell (p.line i) (by rwa [cast_rep]))

include p in
theorem injective (ht : Valid T) (ik : i ≠ k) (other : (R k).Nonempty) :
    Set.InjOn (G.lane i s t) ↑(R i) := by
  obtain ⟨l,hl⟩ := other
  intro u hu w hw eq
  by_contra uw
  let v := (G.lane k s t l-G.lane i s t u)/(k-i)
  let z := G.lane i s t u-v*i
  let V := G.field s t v (rep z)
  have e : G.lane i s t u=v*i+z := by unfold z;ring
  have b : G.lane k s t l=v*k+z := by
    have q : v*(k-i)=G.lane k s t l-G.lane i s t u :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr ik.symm)
    unfold z
    linear_combination -q
  have other : (V.col k).Nonempty := card_pos.mp
    (lt_of_lt_of_le (by decide : 0<5) (p.large hl b))
  have cap := V.cap ht (G.regular p.ok _ _ _) ik other
  have sub (j : K) (h : G.lane i s t j=v*i+z) : G.cell i j ⊆ V.col i :=
    G.include_cell (p.line i) (by rwa [cast_rep])
  have ub := (card_le_card (union_subset (sub u e) (sub w (eq.symm.trans e)))).trans cap
  rw [card_union_of_disjoint (G.dis uw)] at ub
  have := p.full i u hu
  have := p.full i w hw
  omega

include p in
theorem arc (ht : Valid T) : Arc (fun i => (R i).image (G.lane i s t)) := by
  intro x y w yx wx a ha b hb c hc eq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hb
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hc
  by_contra yw
  let v := (G.lane y s t l-G.lane x s t u)/(y-x)
  let z := G.lane x s t u-v*x
  let V := G.field s t v (rep z)
  have through (i j : K) (ix : i ≠ x) (q : v=(G.lane i s t j-G.lane x s t u)/(i-x)) :
      G.lane i s t j=v*i+z := by
    have d := (eq_div_iff (sub_ne_zero.mpr ix)).mp q
    unfold z
    linear_combination -d
  have A : 5 ≤ (V.col x).card := p.large hu (by unfold z;ring)
  have B : 5 ≤ (V.col y).card := p.large hl (through y l yx rfl)
  have C : 5 ≤ (V.col w).card := p.large hm (through w m wx eq)
  obtain ⟨a,ma⟩ := card_pos.mp (by omega : 0 < (V.col x).card)
  obtain ⟨b,mb⟩ := card_pos.mp (by omega : 0 < (V.col y).card)
  obtain ⟨ma,ea⟩ := mem_filter.mp ma
  obtain ⟨mb,eb⟩ := mem_filter.mp mb
  have law := V.rules ht (G.regular p.ok _ _ _) ma mb (by rw [ea,eb];exact yx.symm)
  have := law.three x y w yx.symm wx.symm yw (by omega) (by omega) (by omega)
  omega

#print axioms arc
#print axioms injective
end FullLine
end Torus.Five.Core
