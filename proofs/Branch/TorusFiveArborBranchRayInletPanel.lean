import TorusFiveArborBranchRayInletTriples
namespace Torus.Pencil.Arbor.Depth.BranchRay.Inlet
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
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge
open Torus.Pencil.Arbor.Depth.BranchRay.Foray
open Torus.Pencil.Arbor.Depth.BranchRay.Glen
open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Glass
open Torus.Pencil.Arbor.Depth.Confluence
open Torus.Pencil.Arbor.Depth.BranchRay.Gate
open Torus.Pencil.Arbor.Depth.BranchRay.Gulf
open Torus.Pencil.Arbor.Depth.BranchRay.Glade
open Torus.Pencil.Arbor.Depth.BranchRay.Grotto
variable {δ:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Gale
open Torus.Pencil.Arbor.Depth.BranchRay.Guyot
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.BranchRay.Harbor
open Torus.Pencil.Arbor.Depth.BranchRay.Haven
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Horizon

abbrev panel (M:F→F→ℕ):Prop:=
  ∃a b c:F,a≠b ∧ a≠c ∧ b≠c ∧ ∀i:F,5≤M i a ∧ M i a≤6 ∧ M i c=0

set_option synthInstance.maxSize 12000
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192

theorem finite:∀a∈Matrix.labels,∀b∈Matrix.labels,∀c∈Matrix.labels,
    let M:=Peak.field3 a b c
    (lit M 1 ∨ lit M 2) → (∀i u:F,M i u≠1) → tiny M → panel M:=by decide +kernel

theorem Patch.panel (G:Patch z g r) (V:∀x<3^3,load 3 3 r z x≤7):panel (matrix g 2):=by
  have P:=Inlet.finite _ (G.rows 0).1 _ (G.rows 1).1 _ (G.rows 2).1
  rw [Peak.decode] at P
  have X:lit (matrix g 2) r:=G.diag 0
  apply P
  · rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r G.nz with W|W
    · exact .inl (W ▸ X)
    exact .inr (W ▸ X)
  · intro i u I
    obtain ⟨x,Y,K⟩:=Peak.hit G.good.lip G.color (i:=i) (A:=u) (by omega) r
    have :=V x Y
    have :=G.diag i u
    norm_num only [Nat.reduceAdd] at K
    omega
  exact fun _ _ I=>⟨Matrix.rays_bound G.good G.color I one_ne_zero,
    Matrix.rays_bound G.good G.color I (by decide:(2:F)≠0)⟩

theorem Patch.binary (G:Patch z g r) (V:∀x<3^3,load 3 3 r z x≤7):
    ∃A B:F,A≠B ∧ Binary 3 g A B ∧ ∀i:F,5≤matrix g 2 i A ∧ matrix g 2 i A≤6:=by
  obtain ⟨a,b,c,I,J,K,L⟩:=G.panel V
  refine ⟨a,b,I,?_,fun i=>⟨(L i).1,(L i).2.1⟩⟩
  intro x X
  obtain ⟨i,y,Y,rfl⟩:=breakdown X
  have E:g (put i y)≠c:=by
    intro W
    have M:0<matrix g 2 i c:=Wave.present_iff.mp ⟨y,Y,W⟩
    exact M.ne (L i).2.2.symm
  exact (show ∀a b c d:F,a≠b → a≠c → b≠c → d≠c → d=a ∨ d=b by decide) _ _ _ _ I J K E
end Torus.Pencil.Arbor.Depth.BranchRay.Inlet
