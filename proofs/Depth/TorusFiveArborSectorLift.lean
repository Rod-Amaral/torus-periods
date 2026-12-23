import TorusFiveArborHalvesBridge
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

variable {ρ:ZMod p} {w:ℕ} {X Z:ℤ}

theorem extend (E:Exact p 0 X) (H:matchAt p d 0 ρ X Z) (M:0<m):
    ∃t<p^m, (t:ZMod p)=ρ ∧ fits p m d t X Z:=by
  have K:=hits_class M E H
  rw [←card_filter,pow_zero] at K
  obtain ⟨t,W⟩:=card_pos.mp (K ▸ Nat.zero_lt_one : 0<((range (p^m)).filter
    (fun t=> fits p m d t X Z)).card)
  obtain ⟨T,F₁⟩:=mem_filter.mp W
  exact ⟨t,mem_range.mp T,match_res M E H F₁,F₁⟩

theorem adjust (V:(p:ℤ)^j∣X) (H:matchAt p d j ρ X Z)
    (L:(t:ZMod p)=ρ):fits p (j+1) d t X Z:=by
  apply Int.ModEq.trans H
  have K:(p:ℤ)∣(t:ℤ)-ρ.val:=by
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simp [L]
  rw [Int.modEq_iff_dvd,←sub_mul,←mul_sub,add_comm (j+1) d,pow_add,pow_succ',mul_assoc]
  exact mul_dvd_mul_left _ (mul_dvd_mul K V)

theorem precise (E:Exact p 0 X)
    (H:fits p m d t X Z) (K:fits p m d u X Z):
    (p:ℤ)^m∣(u:ℤ)-t:=by
  have Q:=Int.modEq_iff_dvd.mp ((Int.ModEq.symm H).trans K)
  rw [←sub_mul,←mul_sub,add_comm m d,pow_add,mul_assoc] at Q
  have L:=Nat.prime_iff_prime_int.mp (prime p)
  apply L.pow_dvd_of_dvd_mul_right m (by simpa using E.2)
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ L.ne_zero)).mp Q
end Torus.Pencil.Arbor.Depth.Sector
