import TorusFiveArborPillarLocal
namespace Torus.Pencil.Arbor.Depth.Pillar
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
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

variable {E:F→ℕ}
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Jetty
variable {N₀ T₀ K₀ B₀:ℕ}
open Torus.Pencil.Arbor.Depth.Spire
open Torus.Pencil.Arbor.Depth.Chord
variable {U₁ U₂ U₃ : Finset ℕ} {a₀ b₀ p₀:F}
set_option synthInstance.maxSize 20000
set_option maxHeartbeats 32000000
open Torus.Pencil.Arbor.Depth.Caravan

theorem triples (Q:groupSize 3 2 f A=5) (U:∀l:F,groupSize 3 1 (f ∘ put l) A<3^1):
    ∃i l h:F,i≠l ∧ i≠h ∧ l≠h ∧ matrix f 1 i A=2 ∧ matrix f 1 l A=2 ∧ matrix f 1 h A=1:=by
  rw [matrix_sum,sumcol] at Q
  have K (i:F):matrix f 1 i A<3:=U i
  have :=K 0
  have :=K 1
  have :=K 2
  by_cases W:matrix f 1 0 A=1
  · exact ⟨1,2,0,by decide,by decide,by decide,by omega,by omega,W⟩
  by_cases V:matrix f 1 1 A=1
  · exact ⟨0,2,1,by decide,by decide,by decide,by omega,by omega,V⟩
  exact ⟨0,1,2,by decide,by decide,by decide,by omega,by omega,by omega⟩

theorem nine_five (G:Node 1 z f A B) (Q:5≤groupSize 3 2 f A) (U:groupSize 3 2 f A≤6)
    (M:groupSize 3 2 f A=5→localTight 1 2 z f A):
    PartialPrefix 3 2 5 z f A ∧ ∃x<3^2,f x=A ∧ 7≤need 2 2 5 z x:=by
  by_cases D₁:∀l:F,groupSize 3 1 (f ∘ put l) A<3^1
  · by_cases W:groupSize 3 2 f A=5
    · obtain ⟨i,l,h,I,J,K,L,V,Z⟩:=triples W D₁
      have E (l:F):PartialPrefix 3 1 5 (child z l) (f ∘ put l) A:=
        cut (G.down D₁ l).one.share (by decide)
      have P:=(M W).dominate G.good.lip G.tint (by decide) (E i) L.ge (by decide)
      exact ⟨P,Frost.price_five G.good P I J K W L V Z E⟩
    obtain ⟨P,x,X,C,K⟩:=G.nine Q U (fun Y=>False.elim (W Y))
    have L:=tail_charge (d₁:=1) (b:=2) (D:=6) (d:=5) rfl (by decide) 2 x z
    unfold need at L
    exact ⟨cut P (by decide),x,X,C,by unfold need;omega⟩
  push Not at D₁
  obtain ⟨i,J⟩:=D₁
  have S:Solid 3 1 (f ∘ put i) A:=enough J
  have P:=G.mono_share (by omega) J
  obtain ⟨x,X,C,W⟩:=Reserve.start (k:=0) (b:=1) (D:=6) (G.good.restrict i) (G.mono (by omega) J) S
  have E:=price_step G.good.lip P (i:=i) X C 1
  rw [full_size S] at E
  have L:=tail_charge (d₁:=1) (b:=2) (D:=6) (d:=5) rfl (by decide) 2 (put i x) z
  refine ⟨cut P (by decide),put i x,put_lt i X,C,?_⟩
  norm_num [penalty] at E W
  omega

end Torus.Pencil.Arbor.Depth.Pillar
