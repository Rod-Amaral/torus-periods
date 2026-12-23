import TorusFiveArborBranchRayMeshTwin
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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

theorem other (G:Clan z f A B i l x) (Y:uniform54 (matrix (Matrix.next z i) 2))
    (N:h≠i):∃y<3^3,f (put h y)=B:=by
  by_contra! L
  have H:Solid 3 3 (f ∘ put h) A:=fun y U=>
    (G.node.binary _ (put_lt h U)).resolve_right (L _ U)
  have V:h≠l:=by intro W;subst h;exact L _ G.ext G.opp
  have G':Clan z f A B h l x:=⟨G.node,H,V.symm,G.ext,G.opp,G.budget⟩
  obtain ⟨a,b,e,D,K,J⟩:=large_cells G Y
  have Q:=weak G N D K
  have P:cells z f A i a=15:=by rw [J];simp [kind,D.diff]
  rcases (consequence G').2.2 with T|T
  · obtain ⟨u,v,_,D₁,_,J₁⟩:=large_cells G' T
    have B₁:cells z f A h u=15:=by rw [J₁];simp [kind,D₁.diff]
    by_cases M:u=a
    · subst u;omega
    obtain ⟨w,W,Z⟩:=(show ∀a b:F,∃w:F,w≠a ∧ w≠b by decide) a u
    have X:=line G.node N G.ne V M W Z.symm
    omega
  rw [←(twins G G' N T).1] at Q
  omega

theorem pair (G:Clan z f A B i l x) (G':Clan z f A B h l x) (N:h≠i):
    24≤groupSize 3 3 (f ∘ put l) A ∧
    78≤groupSize 3 4 f A ∧
    cells z f A i=cells z f A h ∧ ∀j:F,cells z f A l j≤cells z f A i j:=by
  have M:78≤groupSize 3 4 f A:=by
    rcases (consequence G).2.2 with P|P
    · obtain ⟨y,Y,C⟩:=other G P N
      exact (G.node.ne ((G'.all _ Y).symm.trans C)).elim
    exact P
  exact ⟨rest G G'.all N G'.ne.symm M,M,twins G G' N M⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
