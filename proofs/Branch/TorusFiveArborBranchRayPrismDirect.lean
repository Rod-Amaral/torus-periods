import TorusFiveArborBranchRayPrismLift
namespace Torus.Pencil.Arbor.Depth.BranchRay.Prism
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay.Route
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {C:F}
variable {α₀ β₀ χ₀ : ℤ}


theorem direct (G:Scene z g A B C) (P:Value z g A α₀) (Q:Value z g B β₀)
    (X:x<3^3) (C₀:g x=C) (N:(x:F)≠i) (L:(x:F)≠l) (I:i≠l)
    (U:Row g i A B C h) (V:matrix (g ∘ put l) 1 e B=2):
    ∃q:ℕ,(q:F)≠0 ∧ Fits z x q α₀ i h ∧ Fits z x q β₀ l e:=by
  obtain ⟨r,R,E,W⟩:=Lens.different3 (x:F) l i C B A L.symm N.symm I.symm
    G.bc.symm G.ac G.ab
  obtain ⟨y,Y⟩:=exists_trio (show 0<matrix (g ∘ put l) 1 e B from by omega)
  obtain ⟨Y₁,D,F₁,_⟩:=spots_mem Y
  have K:=line_match G.basin.color X Y₁ (r:=r) (by rw [D,C₀,F₁];exact E)
  obtain ⟨q,_,T,H⟩:=Sector.extend (edge (by rw [F₁];exact L)) K (by decide:0<2)
  have J:(q:F)≠0:=T.trans_ne R
  have Z:=found Q Y (q:=q) (x:=x) H
  obtain ⟨u,M⟩:=enter G P X C₀ J (i:=i) (by rw [T];exact W)
  have A₁:u=h:=by
    by_contra D₁
    exact overflow G P Q X N L I (U.2.2 _ D₁) V J M Z
  exact ⟨q,J,A₁ ▸ M,Z⟩

theorem same_place (R:(q:F)≠0) (Y:Fits z x q α₀ i h)
    (W:Fits z x q α₀ i e):h=e:=by
  have E:Exact 3 0 (q:ℤ):=by
    refine ⟨by simp,?_⟩
    rw [pow_one]
    intro L
    exact R (by rw [ZMod.natCast_eq_zero_iff];exact_mod_cast L)
  have M (u:F) (D:Fits z x q α₀ i u):
      fits 3 2 3 (place i u) (q:ℤ) (α₀-z x+(↑(3:ℕ):ℤ)^3*q*x):=by
    apply Int.ModEq.trans (Int.ModEq.add_right _ D)
    rw [Int.modEq_iff_dvd]
    convert dvd_zero _ using 1
    ring
  have V:=Sector.precise E (M h Y) (M e W)
  rw [place_add,place_add,add_sub_add_left_eq_sub,←mul_sub,pow_succ'] at V
  have J:((↑(3:ℕ):ℤ)^1)∣(e.val:ℤ)-h.val:=
    (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp V
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff] at J
  simpa using J

end Torus.Pencil.Arbor.Depth.BranchRay.Prism
