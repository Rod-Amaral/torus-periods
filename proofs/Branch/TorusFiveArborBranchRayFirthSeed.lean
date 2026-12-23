import TorusFiveArborBranchRayFirthPlane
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


theorem Plane.same (G:Plane k a n z f) (X:x<3^(k+a+1)):
    f (x%3^(a+1))=f x:=by
  have U:=Nat.mod_lt x (Nat.pow_pos (by decide:0<3) (n:=a+1))
  apply (G.tint.diff (U.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) X).mpr
  apply G.good.lip
  rw [←Int.modEq_iff_dvd,←Nat.cast_pow,Int.natCast_modEq_iff]
  exact Nat.mod_mod _ _

theorem Plane.tips (G:Plane k a n z f):OpenTips a f:=by
  rintro ⟨x,X,K⟩
  apply G.varied
  refine ⟨x,X.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  intro y Y L
  rw [←G.same Y]
  apply K _ (Nat.mod_lt _ (by positivity))
  have D:(↑(3:ℕ):ℤ)^(a+1)∣(y:ℤ)-↑(y%3^(a+1)):=by
    rw [←Int.modEq_iff_dvd,←Nat.cast_pow,Int.natCast_modEq_iff];exact Nat.mod_mod _ _
  simpa only [sub_sub_sub_cancel_left] using dvd_sub L ((pow_dvd_pow _ (Nat.le_succ a)).trans D)

theorem Plane.smallLedger (G:Plane k 0 n z f):∃D:Quorum.Poll,Ledger 0 z f D:=by
  obtain ⟨x,X,V⟩:∃x,x<3^1 ∧ f x≠f 0:=by
    by_contra! L
    exact G.tips ⟨0,by decide,fun y Y _=>L y Y⟩
  have E:0<groupSize 3 1 f (f x):=Wave.present_iff.mp ⟨x,X,rfl⟩
  have R:0<groupSize 3 1 f (f 0):=Wave.present_iff.mp ⟨0,by decide,rfl⟩
  have D:Lens.Woven k (f x) (f 0) 0 f:=by
    have T (A:F) (P:0<groupSize 3 1 f A):3^k≤groupSize 3 (k+1) f A:=by
      rw [G.full]
      exact Nat.le_mul_of_pos_right _ P
    exact ⟨T _ E,T _ R⟩
  have B:Binary 1 f (f x) (f 0):=fun _ Y=>D.binary V G.good G.tint _
    (Y.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have K:=B.total V
  have M:∃D:Quorum.Poll,Quorum.Model 0 f D:=by
    norm_num only at K
    by_cases L:groupSize 3 1 f (f x)=2
    · exact ⟨_,Quorum.scored V B L (by omega)⟩
    exact ⟨_,Quorum.scored V.symm (fun _ X=>(B _ X).symm) (by omega) (by omega)⟩
  obtain ⟨D₁,Z⟩:=M
  refine ⟨D₁,Z,?_,?_⟩
  · intro A X
    have :=Z.scale.small A
    norm_num
    omega
  intro A K
  exact fit_zero Z (by norm_num at K;omega)

theorem Plane.pairs (G:Plane k 1 n z f):∃D:Quorum.Poll,Ledger 1 z f D:=by
  have K:=G.good.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  choose L E using fun i:F=>(G.down i).smallLedger
  refine ⟨_,Firth.up (a:=0) (L:=L) E (G.beam (by decide)) G.low ?_⟩
  intro i A B _ _ _ x X C y Y D _
  exact ((G.low.down G.good.lip i).diff X Y).mp (C.trans D.symm)

end Torus.Pencil.Arbor.Depth.BranchRay.Firth
