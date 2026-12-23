import TorusFiveArborBranchRayValeBudget
namespace Torus.Pencil.Arbor.Depth.BranchRay.Vale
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
open Torus.Pencil.Arbor.Depth.BranchRay.Prism


theorem pair6 (H:Lip 3 z) (P:PartialPrefix 3 1 6 z f A) (Q:groupSize 3 1 f A=2):
    ∃w<3^1,f w=A ∧ 1≤need 1 1 6 z w:=by
  have K₀:0<groupSize 3 1 f A:=by omega
  obtain ⟨w,W⟩:=card_pos.mp K₀
  obtain ⟨Y,C⟩:=mem_filter.mp W
  obtain ⟨o,u,U,rfl⟩:=breakdown (mem_range.mp Y)
  have E:=price_step H P (i:=o) U C 1
  have K:groupSize 3 0 (f ∘ put o) A≤1:=
    le_trans (card_filter_le _ _) (card_range _).le
  norm_num only [Nat.reduceAdd] at E
  exact ⟨_,mem_range.mp Y,C,by omega⟩


structure Spine (z:ℕ→ℤ) (g:ℕ→F) (A i h:F):Prop where
  basin:Basin z g
  many:4≤matrix g 2 i A
  third:groupSize 3 3 g A≤3*matrix g 2 i A
  pair:matrix (g ∘ put i) 1 h A=2
  all:PartialPrefix 3 3 5 z g A
  sub:PartialPrefix 3 2 5 (child z i) (g ∘ put i) A
  tiny:PartialPrefix 3 1 5 (child (child z i) h) ((g ∘ put i) ∘ put h) A

theorem spine (G:Zebra.Cell z g A r):∃i h:F,Spine z g A i h:=by
  obtain ⟨i,D,K,P,T,_⟩:=G.pick
  obtain ⟨h,J,_⟩:=(G.basin.table (mixed G.basin) i).2.2 _ D
  refine ⟨i,h,G.basin,D,K,J,G.aligned,G.rise D P T,?_⟩
  exact trio_push (G.basin.good.restrict i).lip (G.rise D P T)
    (fun _ R _ X C=>(G.bound R X C).trans (by decide)) _

theorem Spine.bills (G:Spine z g A i h)
    (L:∀r:F,r≠0 → ∀x<3^3,g x=A → 3*load 3 5 r z x<groupSize 3 3 g A):
    ∃y<3^3,g y=A ∧ groupSize 3 3 g A+2*matrix g 2 i A+3≤need 3 1 6 z y:=by
  have V:=G.third
  have D:=G.many
  have J:=G.pair
  have U₁:PartialPrefix 3 3 6 z g A:=by
    apply Peak.gather G.basin.good.lip G.all G.sub
    · exact show 0<matrix g 2 i A by omega
    intro r R x X C
    change load 3 5 r z x<matrix g 2 i A
    have :=L r R x X C
    omega
  have W:groupSize 3 3 g A≤14:=by
    have :=(Zebra.minimum G.basin).2
    rw [matrix_sum g 2]
    unfold High at this
    rcases Torus.Pencil.Trio.cases3 A with rfl|rfl|rfl <;>omega
  have K (r:F) (R:r≠0) (x:ℕ) (X:x<3^2) (C:g (put i x)=A):load 2 5 r (child z i) x<2:=by
    have Q:=L _ R _ (put_lt i X) C
    rw [load_step G.basin.good.lip] at Q
    omega
  have H:=G.basin.good.restrict i
  have U₂:PartialPrefix 3 2 6 (child z i) (g ∘ put i) A:=by
    apply Peak.gather H.lip G.sub G.tiny
    · exact show 0<matrix (g ∘ put i) 1 h A by omega
    intro r R x X C
    exact show load 2 5 r (child z i) x<matrix (g ∘ put i) 1 h A from by
      rw [J];exact K _ R x X C
  have U₃:=trio_push H.lip U₂ (fun _ R _ X C=>(K _ R _ X C).trans (by decide)) h
  obtain ⟨y,Y,C,A₁⟩:=pair6 (H.restrict h).lip U₃ J
  have D₁:=price_step H.lip U₂ (i:=h) Y C 1
  have D₂:=price_step G.basin.good.lip U₁ (i:=i) (put_lt h Y) C 1
  refine ⟨_,put_lt i (put_lt h Y),C,?_⟩
  unfold matrix at J ⊢
  norm_num only [Nat.reduceAdd] at D₁ D₂
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Vale
