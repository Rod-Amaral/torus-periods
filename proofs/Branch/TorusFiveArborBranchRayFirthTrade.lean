import TorusFiveArborBranchRayFirthBridge
namespace Torus.Pencil.Arbor.Depth.BranchRay.Firth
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
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}

theorem avoid_hit (H:Beam (j+M) d z) (B:Reciprocal.Block 3 j M σ z Z)
    (J:0<j) (N:0<M) (R:(q:F)≠0) (X:x<3^M) (Y:y<3^M) (W:w<3^(j+M))
    (E:Exact 3 0 ((w:ℤ)-σ x)) (V₀:Reciprocal.Meets 3 d q z (σ x) w M):
    ¬partner 3 M d q Z x y:=by
  intro K
  obtain ⟨t,_,C,V⟩:=Sector.extend E (one_digit rfl (BranchRay.trim V₀ N)) (by omega:0<j+M)
  have D:=(Sector.precise E V₀ (BranchRay.trim V (by omega)))
  have P:=B.change X Y K D
  have A:partner 3 (j+M) d t z (σ x) w:=⟨by rintro rfl;exact E.2 (by simp),V⟩
  have L:=H.unique (B.bound x X) (C.trans_ne R) (B.bound y Y) W P A
  subst w
  apply E.2
  rw [B.dx _ X _ Y]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ J) _

theorem interior_count (H:Beam (j+(a+1)) d z)
    (B:Reciprocal.Block 3 j (a+1) σ z Z) (X:x<3^(a+1)) (R:(q:F)≠0):
    (∑y∈range (3^(a+1)),if partner 3 (a+1) d q Z x y then 1 else 0:ℕ)≤1:=by
  rw [←card_filter]
  apply card_le_one.mpr
  intro y Y v V
  obtain ⟨Y₁,Y₂⟩:=mem_filter.mp Y
  obtain ⟨V₁,V₂⟩:=mem_filter.mp V
  have I:=mem_range.mp Y₁
  have J:=mem_range.mp V₁
  have E:σ y=σ v:=H.unique (B.bound x X) R (B.bound y I) (B.bound v J)
    (B.change X I Y₂ (by simp)) (B.change X J V₂ (by simp))
  have U:=B.dx y I v J
  rw [E,sub_self] at U
  have P:=(mul_eq_zero.mp U.symm).resolve_left
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime 3).ne_zero))
  exact Nat.cast_injective (sub_eq_zero.mp P).symm

theorem trade (H:Beam (j+(a+1)) d z)
    (B:Reciprocal.Block 3 j (a+1) σ z Z) (J:0<j) (R:r≠0) (X:x<3^(a+1))
    (W:∀w∈U,w<3^(j+(a+1)))
    (E:∀w∈U,Exact 3 0 ((w:ℤ)-σ x) ∧ matchAt 3 d 0 r ((w:ℤ)-σ x) (z w-z (σ x)))
    (D:∀y∈U,∀w∈U,¬(3:ℤ)^(a+1)∣(w:ℤ)-y→wt (j+(a+1)) d r ((w:ℤ)-y) (z w-z y)=0):
    Reciprocal.coverage 3 (a+1) U+load (a+1) d r Z x≤3^a:=by
  obtain ⟨V,L,C,Y⟩:=Reciprocal.projected (show a+1≤j+(a+1) by omega) E D
  let cnt (t:ℕ):=∑y∈range (3^(a+1)),if partner 3 (a+1) d (put r t) Z x y then 1 else 0
  have K (t:ℕ):(if t∈V then 1 else 0)+cnt t≤1:=by
    have I:(put r t:F)≠0:=(put_cast _ _).trans_ne R
    by_cases M:t∈V
    · obtain ⟨w,T,A⟩:=Y t M
      rw [ite_eq_left M,show cnt t=0 from sum_eq_zero fun y N=>ite_eq_right
        (avoid_hit H B J (by omega) I X (mem_range.mp N) (W _ T) (E w T).1 A)]
    rw [ite_eq_right M,zero_add]
    exact interior_count H B X I
  have Q:=sum_le_sum (s:=range (3^a)) (fun t _=>K t)
  rw [sum_add_distrib,←card_filter,filter_mem_eq_inter,inter_eq_right.mpr L,sum_const,
    card_range,smul_eq_mul,mul_one] at Q
  apply le_trans (Nat.add_le_add C _) Q
  unfold load cnt
  rw [sum_comm (s:=range (3^a))]
  exact sum_le_sum (fun y N=>charged X (mem_range.mp N) d r Z)

end Torus.Pencil.Arbor.Depth.BranchRay.Firth
