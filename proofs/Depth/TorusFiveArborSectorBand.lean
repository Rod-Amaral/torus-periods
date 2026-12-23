import TorusFiveArborSectorDescend
namespace Torus.Pencil.Arbor.Depth.Sector
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}

variable {ρ I L α:ZMod p} {φ:ℕ→ZMod p}

def band (p m:ℕ) [Fact p.Prime] (φ:ℕ→ZMod p) (I α:ZMod p):Finset ℕ:=
  ((range (p^m)).filter fun y=>φ (put I y)=α).image (put I)

theorem band_card (I α:ZMod p): (band p m φ I α).card=groupSize p m (φ ∘ put I) α:=
  card_image_of_injective _ (put_injective I)

theorem band_subset (I α:ZMod p):band p m φ I α⊆range (p^(m+1)):=by
  intro w H
  obtain ⟨y,Y,rfl⟩:=mem_image.mp H
  exact mem_range.mpr (put_lt _ (mem_range.mp (mem_filter.mp Y).1))

theorem band_sep (K:L≠I):Disjoint (band p m φ I α) (band p m φ L α):=by
  apply disjoint_left.mpr
  intro w W V
  obtain ⟨x,_,rfl⟩:=mem_image.mp W
  obtain ⟨y,_,E⟩:=mem_image.mp V
  apply K
  simpa only [put_cast] using congrArg (fun u:ℕ=>(u:ZMod p)) E

theorem band_slope (H:Lip p z) (P:PartialPrefix p m D (child z L) (φ ∘ put L) α)
    (Q:d≤D) (Y:y<p^m) (C:φ (put L y)=α)
    (M:matchAt p d 0 ρ ((put L y:ℤ)-x) (z (put L y)-z x)):
    ∀w∈band p m φ L α, matchAt p d 0 ρ ((w:ℤ)-x) (z w-z x):=by
  intro w W
  obtain ⟨u,U,rfl⟩:=mem_image.mp W
  obtain ⟨X,V⟩:=mem_filter.mp U
  have B:(p:ℤ)^(d+1)∣z (put L u)-z (put L y):=by
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ Q).trans (P _ Y C _ (mem_range.mp X) V))
  rw [matchAt,show 0+1+d=d+1 by omega] at M ⊢
  have T:z (put L y)≡z (put L u) [ZMOD (p:ℤ)^(d+1)]:=Int.modEq_iff_dvd.mpr B
  apply ((T.symm.sub_right _).trans M).trans
  rw [mul_assoc,mul_assoc,pow_succ]
  apply Int.ModEq.mul_left'
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast]
end Torus.Pencil.Arbor.Depth.Sector
