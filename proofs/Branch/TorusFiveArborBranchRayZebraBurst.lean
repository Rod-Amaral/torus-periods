import TorusFiveArborBranchRayZebraGain
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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


theorem Side.burst (G:Side z g r):
    ∃ρ:F,ρ≠0 ∧ ∃x<3^4,12≤load 4 5 ρ z x:=by
  by_contra! Q
  have E (i:F):∃D:Quorum.Poll,Quorum.Model 2 (g ∘ put i) D:=
    Route.model (G.basin i) (fun u=>Chord.lower_gain ((G.gain Q u).down i) (by decide))
  choose L E using E
  have P:=Quorum.Model.join E (Chord.rules G.good G.color (G.gain Q) E)
  obtain ⟨D,P⟩:=(show ∃D:Quorum.Poll,Quorum.Model 3 g D from ⟨_,P⟩)
  have T:=P.scale
  have U (u:F):D.win u+D.seen u=27:=(P.count u).symm.trans (G.total u)
  have S (u:F):D.win u<27:=by
    have :=T.small u;have :=U u;omega
  have J (u v w:F) (X:u≠v) (Y:u≠w) (Z:v≠w):
      0<D.win u → 0<D.win v → False:=by
    intro W V
    obtain ⟨K₁,K₂⟩:=T.few u v w X Y Z W V
    have :=U w
    norm_num at K₂
    omega
  have L:=T.mass
  rw [sum3] at L
  have K₁:=J 0 1 2 (by decide) (by decide) (by decide)
  have K₂:=J 0 2 1 (by decide) (by decide) (by decide)
  have K₃:=J 1 2 0 (by decide) (by decide) (by decide)
  have S₁:=S 0;have S₂:=S 1;have S₃:=S 2
  change D.win 0+D.win 1+D.win 2=27 at L
  by_cases X:0<D.win 0
  · have J₁:=Nat.eq_zero_of_not_pos (K₁ X)
    have J₂:=Nat.eq_zero_of_not_pos (K₂ X)
    omega
  exact K₃ (by omega) (by omega)


end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
