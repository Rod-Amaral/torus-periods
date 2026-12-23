import TorusFiveArborBranchRayRich
namespace Torus.Pencil.Arbor.Depth.BranchRay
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
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}

variable {X Y Z:ℤ}

theorem shifts (a b h:F) (A:a≠0) (B:b≠0):h=0 ∨ h=a ∨ h=b ∨ h=a+b:=by
  revert a b h
  decide

theorem step_unit (X K:ℤ) (E:¬(3:ℤ)^2∣X) (V:X=3*K):(K:F)≠0:=by
  intro W
  apply E
  rw [V,pow_succ',pow_one]
  exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp W)

theorem choices (R:r≠0) (U:(q:F)=r) (U':(q':F)=r) (K:¬(3:ℤ)^2∣(q':ℤ)-q)
    (L:¬(3:ℤ)∣X) (M:(3:ℤ)∣Y-X) (N:¬(3:ℤ)^2∣Y-X)
    (H:matchAt 3 d 0 r X Z):
    fits 3 2 d q X Z ∨ fits 3 2 d q' X Z ∨ fits 3 2 d q Y Z ∨ fits 3 2 d q' Y Z:=by
  have P:(↑(3:ℕ):ℤ)∣(q':ℤ)-q:=by
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simp [U,U']
  obtain ⟨j,J⟩:=P
  obtain ⟨k,K₁⟩:=M
  obtain ⟨w,W,A₁⟩:=solve (adjust (by simp) H U)
  rw [zero_add,pow_one] at A₁
  obtain ⟨h,H₁⟩:=Int.modEq_iff_dvd.mp A₁.symm
  norm_num only [Nat.cast_ofNat] at H₁
  have B₁:(j*X:F)≠0:=mul_ne_zero (step_unit _ _ K J)
    (by rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd])
  have B₂:(q*k:F)≠0:=mul_ne_zero (by rw [U];exact R) (step_unit _ _ N K₁)
  have reduce (u:ℕ) (v:ℤ) (V:(3:ℤ)^2∣w-u*v):fits 3 2 d u v Z:=by
    rw [fits,W,add_comm 2,pow_add,mul_assoc]
    exact Int.ModEq.mul_left' (Int.modEq_iff_dvd.mpr V).symm
  have A₂:(q':ℤ)=q+3*j:=by omega
  have A₃:Y=X+3*k:=by omega
  rw [sub_eq_iff_eq_add] at H₁
  rcases shifts _ _ (h:F) B₁ B₂ with D₁|D₁|D₁|D₁
  · left
    apply reduce
    rw [H₁,add_sub_cancel_right,pow_succ',pow_one]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp D₁)
  · right;left
    apply reduce
    rw [H₁,A₂,show 3*h+(q:ℤ)*X-((q:ℤ)+3*j)*X=3*(h-j*X) by ring,pow_succ',pow_one]
    apply mul_dvd_mul_left
    rw [show (3:ℤ)=(↑(3:ℕ):ℤ) by norm_num,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,D₁,sub_self]
  · right;right;left
    apply reduce
    rw [H₁,A₃,show 3*h+(q:ℤ)*X-q*(X+3*k)=3*(h-q*k) by ring,pow_succ',pow_one]
    apply mul_dvd_mul_left
    rw [show (3:ℤ)=(↑(3:ℕ):ℤ) by norm_num,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,D₁,sub_self]
  right;right;right
  apply reduce
  rw [H₁,A₂,A₃,show 3*h+(q:ℤ)*X-(q+3*j)*(X+3*k)=3*(h-(j*X+q*k)-3*j*k)
    by ring,pow_succ',pow_one]
  apply mul_dvd_mul_left
  rw [show (3:ℤ)=(↑(3:ℕ):ℤ) by norm_num,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,D₁,
    sub_self,show (↑(3:ℕ):F)=0 by decide,zero_mul]
end Torus.Pencil.Arbor.Depth.BranchRay
