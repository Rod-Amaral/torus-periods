import TorusFiveArborSectorProjection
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

variable {ρ I L α β:ZMod p} {φ:ℕ→ZMod p}

def Shield (p m t D:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (φ:ℕ→ZMod p) (α:ZMod p):Prop:=
  ∀d:ℕ,t<d→d<D→∀ρ:ZMod p,ρ≠0→∀x<p^m,φ x=α→
  ∀j<m,∀U:Finset ℕ,U⊆range (p^m)→
    (∀y∈U,(p:ℤ)^j∣(y:ℤ)-x ∧ matchAt p d j ρ ((y:ℤ)-x) (z y-z x))→
    U.card≤p^(m-(j+1))

theorem put_injective (I:ZMod p):Function.Injective (put I):=by
  intro u v E
  simpa only [put_div] using congrArg (fun n:ℕ=>n/p) E

theorem transfer (H:Lip p z) (I:ZMod p)
    (V:(p:ℤ)^j∣(y:ℤ)-x ∧ matchAt p d j ρ ((y:ℤ)-x) (child z I y-child z I x)):
    (p:ℤ)^(j+1)∣(put I y:ℤ)-put I x ∧
      matchAt p d (j+1) ρ ((put I y:ℤ)-put I x) (z (put I y)-z (put I x)):=by
  rw [dx,dy H,pow_succ']
  refine ⟨mul_dvd_mul_left _ V.1,?_⟩
  rw [matchAt,show j+1+1+d=j+1+d+1 by omega,pow_succ' _ (j+1+d),
      mul_left_comm ((p:ℤ)^d*ρ.val) p ((y:ℤ)-x)]
  exact Int.ModEq.mul_left' V.2

theorem aim (T:Tint p (m+1) d z φ) (X:x<p^m) (Y:y<p^m)
    (C:φ (put I x)=α) (B₁:φ (put L y)=β) (K:α-β=ρ*(I-L)) (Z:L≠I):
    Exact p 0 ((put I x:ℤ)-put L y) ∧
    matchAt p d 0 ρ ((put I x:ℤ)-put L y) (z (put I x)-z (put L y)):=by
  refine ⟨⟨by simp,?_⟩,?_⟩
  · rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa only [Int.cast_natCast,put_cast] using Z
  rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc]
  apply (T _ (put_lt L Y) _ (put_lt I X)).trans
  rw [pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val,C,B₁]
  exact K
end Torus.Pencil.Arbor.Depth.Sector
