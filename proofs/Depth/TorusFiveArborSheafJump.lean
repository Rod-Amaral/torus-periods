import TorusFiveArborSheafMass
namespace Torus.Pencil.Arbor.Depth.Sheaf
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c : ℕ} {X Z:ℤ}

theorem near (K:0<k) (B:(p:ℤ)^k∣(y:ℤ)-x) (d:ℕ) (r:F) (z:ℕ→ℤ):
    mass k d r z x y = p^(k-1)*(if (p:ℤ)^(k+d)∣z y-z x then 1 else 0):=by
  have E (q:ℕ):Meets p d q z x y k ↔ (p:ℤ)^(k+d)∣z y-z x:=by
    have I:(p:ℤ)^(k+d)∣(p:ℤ)^d*q*((y:ℤ)-x):=by
      rw [add_comm,pow_add,mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right B _)
    exact ⟨fun T=>Int.ModEq.dvd_iff T |>.mpr I,fun J=>Int.modEq_iff_dvd.mpr (dvd_sub I J)⟩
  unfold mass
  simp_rw [E]
  rw [sum_const,smul_eq_mul,number K]

theorem further (B:(p:ℤ)^k∣(y:ℤ)-x) (d:ℕ) (r:F) (z:ℕ→ℤ):
    mass (k+1) d r z x y = p^k*(if matchAt p d k r ((y:ℤ)-x) (z y-z x) then 1 else 0):=by
  have E (q:ℕ) (Q:q∈rays (k+1) r):
      (if Meets p d q z x y (k+1) then 1 else 0:ℕ)=
      if matchAt p d k r ((y:ℤ)-x) (z y-z x) then 1 else 0:=by
    have I:Meets p d q z x y (k+1) ↔ matchAt p d k r ((y:ℤ)-x) (z y-z x):=
      ⟨fun H=>(signal H (mem_filter.mp Q).2).resolve_right (not_not.mpr B),
        fun H=>adjust B H (mem_filter.mp Q).2⟩
    simp only [I]
  rw [mass,sum_congr rfl E,sum_const,smul_eq_mul,number (by omega),Nat.add_sub_cancel]

theorem jump (K:0<k) (d:ℕ) (r:F) (z:ℕ→ℤ) (x y:ℕ):
    mass k d r z x y + p^k*(if (p:ℤ)^k∣(y:ℤ)-x ∧ matchAt p d k r ((y:ℤ)-x) (z y-z x)
      then 1 else 0) = mass (k+1) d r z x y +
        p^(k-1)*(if (p:ℤ)^k∣(y:ℤ)-x ∧ (p:ℤ)^(k+d)∣z y-z x then 1 else 0):=by
  by_cases B:(p:ℤ)^k∣(y:ℤ)-x
  · rw [near K B,further B,add_comm]
    simp [B]
  obtain ⟨j,J,E⟩:=locate B
  rw [far E J,far E (show j<k+1 by omega)]
  simp [B]

end Torus.Pencil.Arbor.Depth.Sheaf
