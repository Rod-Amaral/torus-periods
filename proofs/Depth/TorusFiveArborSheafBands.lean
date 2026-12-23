import TorusFiveArborSheafEquity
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

def band (p j d:ℕ) (X Z:ℤ):ℕ:=
  ∑u∈range (p^j),if fits p j d u X Z then 1 else 0

theorem band_value (W:Z=(p:ℤ)^d*X) (j:ℕ) (Y:ℤ):
    band p j d Y Z = if ((Y.gcd (p^j:ℕ):ℕ):ℤ)∣X then Y.gcd (p^j:ℕ) else 0:=by
  have E (u:ℕ):fits p j d u Y Z ↔ X ≡ (u:ℤ)*Y [ZMOD (p^j:ℕ)]:=by
    rw [fits,W,add_comm j,pow_add,mul_assoc,Nat.cast_pow]
    exact ⟨Int.ModEq.mul_left_cancel' (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
      fun h=>h.mul_left'⟩
  unfold band
  simp_rw [E]
  rw [sum_range,←Shear.hits,Shear.hits_eq (Nat.pow_pos (prime p).pos)]

theorem band_far (N:¬(p:ℤ)^(j+1)∣X) (d:ℕ) (Z:ℤ):
    band p (j+1) d X Z=band p j d X Z:=by
  have E:X.gcd (p^(j+1):ℕ)=X.gcd (p^j:ℕ):=by
    obtain ⟨e,L,W⟩:=locate N
    rw [Shear.gcd_at (prime p) L W.1 W.2]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ L) with rfl|K
    · rw [Int.gcd_eq_natAbs_right (by rw [Nat.cast_pow];exact W.1),Int.natAbs_natCast]
    rw [Shear.gcd_at (prime p) K W.1 W.2]
  by_cases H:(p:ℤ)^d∣Z
  · obtain ⟨u,T⟩:=H
    rw [band_value T,band_value T,E]
  have F₁ (k:ℕ):band p k d X Z=0:=by
    apply sum_eq_zero
    intro q _
    apply ite_eq_right
    intro M
    obtain ⟨u,T,_⟩:=solve M
    exact H ⟨u,T⟩
  rw [F₁,F₁]

omit [Fact p.Prime] in
theorem band_near (B:(p:ℤ)^j∣X) (d:ℕ) (Z:ℤ):
    band p j d X Z=p^j*(if (p:ℤ)^(j+d)∣Z then 1 else 0):=by
  have E (u:ℕ):fits p j d u X Z ↔ (p:ℤ)^(j+d)∣Z:=by
    have I:(p:ℤ)^(j+d)∣(p:ℤ)^d*u*X:=by
      rw [add_comm,pow_add,mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right B _)
    exact ⟨fun T=>Int.ModEq.dvd_iff T |>.mpr I,fun J=>Int.modEq_iff_dvd.mpr (dvd_sub I J)⟩
  unfold band
  simp_rw [E]
  rw [sum_const,smul_eq_mul,card_range]

end Torus.Pencil.Arbor.Depth.Sheaf
