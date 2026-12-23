import TorusFiveArborWavePrefix
namespace Torus.Pencil.Arbor.Depth.Wave
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}

theorem compare (R:Exact p₀ j I) (U:matchAt p₀ d j ρ I O) (V:matchAt p₀ e j σ I O)
    (J:d≤e):ρ=(p₀:ZMod p₀)^(e-d)*σ:=by
  obtain ⟨u,D⟩:=R.1
  have K:(u:ZMod p₀)≠0:=by
    intro W
    apply R.2
    rw [D,pow_succ]
    apply mul_dvd_mul_left
    rw [←Int.modEq_zero_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_zero]
    exact W
  have M:=U.symm.trans (V.of_dvd (pow_dvd_pow _ (show j+1+d≤j+1+e by omega)))
  have G:(p₀:ℤ)^e=p₀^d*(p₀:ℤ)^(e-d):=by rw [←pow_add,Nat.add_sub_of_le J]
  rw [D,G,show j+1+d=j+d+1 by omega,pow_succ,pow_add,
    show (p₀:ℤ)^d*ρ.val*(p₀^j*u)=p₀^j*(p₀:ℤ)^d*(ρ.val*u) by ring,
    show (p₀:ℤ)^d*(p₀:ℤ)^(e-d)*σ.val*(p₀^j*u)=
      p₀^j*(p₀:ℤ)^d*((p₀:ℤ)^(e-d)*σ.val*u) by ring] at M
  have A:=Int.ModEq.mul_left_cancel' (show (p₀:ℤ)^j*p₀^d≠0 from mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p₀).ne_zero))
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p₀).ne_zero))) M
  rw [←ZMod.intCast_eq_intCast_iff] at A
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,ZMod.natCast_zmod_val] at A
  exact mul_right_cancel₀ K A

theorem unique_class (R:Exact p₀ j I) (U:matchAt p₀ d j ρ I O) (V:matchAt p₀ e j σ I O)
    (W:(d,ρ)∈Allowed p₀ (b+1)) (Y₁:(e,σ)∈Allowed p₀ (b+1)):
    (d,ρ)=(e,σ):=by
  obtain ⟨D,N⟩:=allowed_iff.mp W
  obtain ⟨E,Z⟩:=allowed_iff.mp Y₁
  rcases lt_trichotomy d e with h|h|h
  · have K:=compare R U V h.le
    rw [ZMod.natCast_self,zero_pow (by omega:e-d≠0),zero_mul] at K
    rcases N with L|L
    · contradiction
    omega
  · subst e
    simpa using congrArg (Prod.mk d) (compare R U V le_rfl)
  have K:=compare R V U h.le
  rw [ZMod.natCast_self,zero_pow (by omega:d-e≠0),zero_mul] at K
  rcases Z with L|L
  · contradiction
  omega

end Torus.Pencil.Arbor.Depth.Wave
