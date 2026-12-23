import TorusFiveArborBranchRayTideJump
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tide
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
variable {e c q' w' : ℕ} {X Z:ℤ}

open Torus.Pencil.Arbor.Depth.BranchRay.Moment

theorem select (G:(p:ℤ)^1∣(y:ℤ)-x):
    Moment.step p x y=0 ↔ (p:ℤ)^2∣(y:ℤ)-x:=by
  rw [Moment.step,ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [pow_one] at G
  have K:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr (prime p).ne_zero
  rw [←mul_dvd_mul_iff_left K,Int.mul_ediv_cancel' G,pow_two]

theorem joint (G:∀s∈V,(p:ℤ)^1∣(s:ℤ)-x) (q d:ℕ) (z:ℕ→ℤ):
    subsetCount p d q 1 x z V=#(Sheaf.joint p 2 d z x V):=by
  unfold subsetCount panel Sheaf.joint
  rw [filter_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro y Y
  rw [select (G y Y),and_comm]
  apply and_congr_right
  intro X
  have W:(p:ℤ)^(2+d)∣(p:ℤ)^d*q*((y:ℤ)-x):=by
    rw [add_comm,pow_add,mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right X _)
  rw [Moment.test,Moment.error]
  exact dvd_sub_left W

/-- Two occupied input labels on a projection line suffice to reduce the
exterior coverage threshold by a factor approaching the prime. -/
theorem divisibility (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:a+2≤b) (A:x∈V) (G:∀s∈V,(p:ℤ)^1∣(s:ℤ)-x) (N:Narrow p d r z x V)
    (C:p^a<Reciprocal.coverage p (a+2) U):
    p^(a+1)∣(Sheaf.joint p 2 d z x V).card:=by
  obtain ⟨q,D⟩:=Tide.power H P R L A G N C
  rwa [joint G] at D

theorem colours (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:a+2≤b) (C:p^a<Reciprocal.coverage p (a+2) U)
    (B:Block p 2 h σ z g) (E:2+h=b+1) (I:∀x<p^h,σ x∈V)
    (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (N:∀x<p^h,Narrow p d r z (σ x) V)
    (T:Tint p h e g f) (D:e<d) (u:F):p^(a+1)∣groupSize p h f u:=by
  refine Sheaf.merge T D (fun x X=>?_) u
  rw [←Sheaf.inner B X I (by rw [E];exact P.inside)]
  exact divisibility H P R L (I _ X) (G _ (I _ X)) (N x X) C

end Torus.Pencil.Arbor.Depth.BranchRay.Tide
