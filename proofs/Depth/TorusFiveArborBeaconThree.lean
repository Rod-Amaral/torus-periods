import TorusFiveArborBeaconForced
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
variable {I J L U V W:ZMod 3} {g₃:ℕ→ZMod 3}
open Torus.Pencil.Fuse.Arbor

theorem row_excludes (T:Tint 3 (a+2) d z g₃) (H:Feasible 3 (a+2) n z)
    (li:L≠I) (ji:J≠I) (jl:J≠L) (S:Solid 3 (a+1) (g₃ ∘ put L) V)
    (Y:y<3^(a+1)) (C:g₃ (put J y)=U) (N:V≠U):
    TwoTones 3 (a+1) (g₃ ∘ put I) U:=by
  refine ⟨V,?_⟩
  intro x X
  by_contra! R
  change g₃ (put I x)≠U ∧ g₃ (put I x)≠V at R
  obtain ⟨r,Hr,P,Q⟩:=affineThree li ji jl R.2.symm R.1.symm N.symm
  have B:=T.count X (show g₃ (put I x)=g₃ (put I x) from rfl) li
    (show V-g₃ (put I x)=r*(L-I) by rw [←P];ring)
  rw [solidTotal S] at B
  have A:=T.count X (show g₃ (put I x)=g₃ (put I x) from rfl) ji
    (show U-g₃ (put I x)=r*(J-I) by rw [←Q];ring)
  have D:0<groupSize 3 (a+1) (g₃ ∘ put J) U:=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,C⟩⟩
  have h:=sum_le_sum_of_subset (f:=mass 3 (a+1) d z I x r)
    (subset_univ ({J,L}:Finset (ZMod 3)))
  rw [sum_pair jl] at h
  have W:=load_any (d:=d) H.free (put_lt I X) Hr
  rw [load_step H.lip] at W
  change mass 3 (a+1) d z I x r J + mass 3 (a+1) d z I x r L≤cross (a+1) d r z I x at h
  omega

theorem ternary_outside (T:Tint 3 (a+2) (t+1) z g₃) (H:Feasible 3 (a+2) n z)
    (li:L≠I) (S:Solid 3 (a+1) (g₃ ∘ put L) V) (N:V≠U)
    (O:OpenLevels 3 (a+1) (t+1) D z g₃ U) (K:t+1<D):
    Forced 3 a t D (child z I) (g₃ ∘ put I) U:=by
  by_cases P:∃j:ZMod 3,j≠I ∧ ∃y<3^(a+1),g₃ (put j y)=U
  · obtain ⟨j,ji,y,Y,C⟩:=P
    have jl:j≠L:=by rintro rfl;exact N ((S y Y).symm.trans C)
    exact binary_outside T H li S N (row_excludes T H li ji jl S Y C N) O K
  push Not at P
  exact .inl (O.lock H T K P)
end Torus.Pencil.Arbor.Depth
