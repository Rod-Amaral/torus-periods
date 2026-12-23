import TorusFiveArborBranchRayFirthLedger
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


structure Plane (k a n:ℕ) (z:ℕ→ℤ) (f:ℕ→F):Prop where
  good:Feasible 3 (k+a+1) n z
  tint:Tint 3 (k+a+1) a z f
  varied:¬ConstantClass (k+a+1) a f

theorem Plane.low (G:Plane k a n z f):Tint 3 (a+1) a z f:=Refract.trim_tint G.tint (by omega)

theorem Plane.full (G:Plane k a n z f) (A:F):groupSize 3 (k+a+1) f A=3^k*groupSize 3 (a+1) f A:=
  Refract.scale G.good.lip G.tint A

theorem Plane.down (G:Plane k (a+1) (n+1) z f) (i:F):
    Plane k a n (child z i) (f ∘ put i):=
  ⟨G.good.restrict i,G.tint.down G.good.lip i,fun Q=>G.varied Q.up⟩

theorem Plane.different (G:Plane k a n z f) (A:F):∃y<3^(k+a+1),f y≠A:=by
  by_contra! R
  have P:0<3^(k+a+1):=by positivity
  exact G.varied ⟨0,P,fun y Y _=>(R y Y).trans (R _ P).symm⟩

theorem Plane.flat (G:Plane k a n z f) (O:∀A:F,OpenLevels 3 (k+a) a D z f A)
    (X:x<3^(a+1)):Fibre.Flat 3 (a+1) k D z x:=by
  induction a generalizing n x z f with
  | zero=>
    cases k with
    | zero=>
      intro h Y
      rw [pow_zero] at Y
      rw [show h=0 by omega,mul_zero,add_zero,sub_self];exact dvd_zero _
    | succ k=>
      have X₁:x<3^(k+2):=X.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨y,Y,N⟩:=G.different (f x)
      have V:=finish_levels (by decide) (G.good.raise_height (Nat.le_succ n)) G.tint X₁ Y N.symm
        (O (f x))
      intro v E
      have W:x+3^1*v<3^(k+2):=by
        rw [pow_succ' _ (k+1),pow_one]
        rw [pow_one] at X
        omega
      exact V _ X₁ (Nat.ModEq.refl _) _ W 1 le_rfl (by
        rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_sub_cancel_left];exact dvd_mul_right _ _)
  | succ a ih=>
    have h₁:=G.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    have V (A:F):OpenLevels 3 (k+a) a D (child z i) (f ∘ put i) A:=by
      obtain ⟨y,Y,N⟩:=(G.down (i+1)).different A
      exact (O A).step G.good G.tint ⟨i+1,by simp,y,Y,N⟩
    intro w W
    have E:=ih (G.down i) V U w W
    rw [show put i u+3^(a+1+1)*w=put i (u+3^(a+1)*w) by
      unfold put;rw [pow_succ' _ (a+1)];ring,dy G.good.lip,
      show a+1+1+D=a+1+D+1 by omega,pow_succ']
    exact mul_dvd_mul_left _ E

theorem Plane.beam (G:Plane k a n z f) (D:d≤a+1):Beam (a+1) d z:=by
  have H:=G.good
  rw [show k+a+1=a+1+k by omega] at H
  exact Firth.beam H (fun _ X=>G.flat (D:=d) (fun _ _ W J=>by omega) X)

end Torus.Pencil.Arbor.Depth.BranchRay.Firth
