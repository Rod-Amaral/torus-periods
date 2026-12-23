import TorusFiveArborOrbitRayLine
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}
open ArcGap TangentProof Interp
variable {I:Type} [Fintype I] {U:I→XY p} {T:Tangents S d}
variable {f g:ℕ→(ZMod p)[X]} {A B:(ZMod p)[X]}

def binary (n:ℕ) (W X₀:Pt→K) (A:K[X]) (u:Pt):K:=
   ∑i∈range (n+1),A.coeff i*(W u^(n-i)*X₀ u^i)

theorem Viewpoint.binary_shape (P:Viewpoint S O W X₀) (n:ℕ) (A:K[X]):
    Shape n (binary n W X₀ A):=by
  apply Shape.sum (f:=fun i u=>A.coeff i*(W u^(n-i)*X₀ u^i))
  intro i I
  have K₁:=mem_range.mp I
  have H:=((Shape.power P.fw (n-i)).mul (Shape.power P.fx i)).scale (A.coeff i)
  rwa [Nat.sub_add_cancel (by omega:i≤n)] at H

theorem Viewpoint.binary_vanish (P:Viewpoint S O W X₀) (B:0<n) (A:K[X]):
    binary n W X₀ A O=0:=by
  apply sum_eq_zero
  intro i _
  rw [P.frame.vanish.1,P.frame.vanish.2]
  by_cases E:i=0
  · subst i;rw [Nat.sub_zero,zero_pow B.ne',zero_mul,mul_zero]
  rw [zero_pow E,mul_zero,mul_zero]

theorem binary_eval (R:W u≠0) (B:A.natDegree≤n):
    binary n W X₀ A u=A.eval (X₀ u/W u)*W u^n:=by
  rw [binary,eval_eq_sum_range' (Nat.lt_succ_iff.mpr B),sum_mul]
  apply sum_congr rfl
  intro i I
  have J:i≤n:=Nat.lt_succ_iff.mp (mem_range.mp I)
  rw [div_pow,pow_sub₀ _ R J]
  ring

def restore (n:ℕ) (W X₀:Pt→K) (g:ℕ→K[X]) (u:Pt):K:=
    ∑j∈range (n+1),binary (n-j) W X₀ (g j) u

theorem Viewpoint.restore_shape (P:Viewpoint S O W X₀) (g:ℕ→K[X]) (n:ℕ):
    Shape n (restore n W X₀ g):=by
  apply Shape.sum (f:=fun j=>binary (n-j) W X₀ (g j))
  exact fun j _=>(P.binary_shape _ _).mono (by omega)

theorem restore_eval (B:∀j,(g j).natDegree≤n-j) (R:W u≠0):
    restore n W X₀ g u=charts n g (coord W X₀ u)*W u^n:=by
  rw [restore,charts,sum_mul]
  apply sum_congr rfl
  intro j J
  have Q:j≤n:=Nat.lt_succ_iff.mp (mem_range.mp J)
  rw [binary_eval R (B j),coord]
  dsimp only
  rw [inv_pow,pow_sub₀ _ R Q]
  ring


end
end Torus.OrbitRay
