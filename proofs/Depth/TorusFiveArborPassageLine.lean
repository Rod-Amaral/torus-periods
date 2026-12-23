import TorusFiveArborPassageFresh
namespace Torus.Pencil.Arbor.Depth.Passage
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f g : ℕ → ZMod p}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.BranchRay.Flow
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Jetty
local notation "F" => ZMod 3
variable {M:ℕ}

theorem line {f:ℕ→ZMod p} {A i l:ZMod p}
    (H:Feasible p (m+2) n z) (P:PartialPrefix p (m+1) d (child z i) f A)
    (I:l≠i) (X:x<p^(m+1)) (C:f x=A) (Y:y<p^(m+1))
    (Q:Exact p d (z (put l y)-z (put i x))):RoomAt p m d (child z i) f A:=by
  obtain ⟨⟨c,E⟩,V⟩:=Q
  have B:(c:ZMod p)≠0:=by
    intro W
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at W
    apply V
    rw [E,pow_succ]
    exact mul_dvd_mul_left _ W
  let r:ZMod p:=c/(l-i)
  have R:r≠0:=div_ne_zero B (sub_ne_zero.mpr I)
  refine ⟨r,R,?_⟩
  intro u U T
  have K:0<cross (m+1) d r z i u:=by
    by_contra! L
    apply no_match I Y (Nat.eq_zero_of_le_zero L)
    unfold matchAt
    rw [show 0+1+d=d+1 by omega,mul_assoc]
    have J:z (put l y)-z (put i u) ≡ z (put l y)-z (put i x) [ZMOD (p:ℤ)^(d+1)]:=by
      rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_left,dy H.lip,pow_succ']
      exact mul_dvd_mul_left _ (P x X C u U T)
    apply J.trans
    rw [E,pow_succ]
    apply Int.ModEq.mul_left'
    rw [←ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr I)).symm
  have Z:=load_any (d:=d) H.free (put_lt i U) R
  rw [load_step H.lip,pow_succ'] at Z
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  omega

end Torus.Pencil.Arbor.Depth.Passage
