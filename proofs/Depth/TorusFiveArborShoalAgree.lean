import TorusFiveArborShoalSlack
namespace Torus.Pencil.Arbor.Depth.Shoal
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
open Torus.Pencil.Arbor.Depth.Pillar

theorem Slack.agree (G:Slack m k j q R f g A i B) (X:x<3^(m+1)) (C:f x=A):g x=B:=by
  by_contra D
  obtain ⟨N,r,R,V,K⟩:=G.move X C D
  obtain ⟨h,J,H⟩:=Torus.Pencil.Trio.other N
  have E:(x:F)-i=h-(x:F):=(show ∀v i h:F,v≠i → h≠i → h≠v → v-i=h-v by decide) _ _ _ N J H
  let L:=track m f g A r x
  let M:=track m f g A (-r) x
  have Q (w:ℕ) (W:w∈pocket m f A h):w∈L ∨ g w=B ∧ w∈M:=by
    obtain ⟨Y,U,T⟩:=pocket_info W
    by_cases Z:g w=B
    · refine .inr ⟨Z,mem_filter.mpr ⟨mem_range.mpr Y,U,by rw [T];exact H,?_⟩⟩
      rw [Z,T,←E]
      linear_combination -V
    refine .inl (mem_filter.mpr ⟨mem_range.mpr Y,U,by rw [T];exact H,?_⟩)
    linear_combination G.direction X C R K Y U Z - V
  have F₁:Disjoint (pocket m f A i) (pocket m f A h):=by
    rw [disjoint_left]
    intro u U W
    exact J ((pocket_info W).2.2.symm.trans (pocket_info U).2.2)
  have S (V₁:Finset ℕ) (Y:pocket m f A i ∪ pocket m f A h⊆V₁):k+j≤V₁.card:=by
    have :=card_le_card Y
    rw [card_union_of_disjoint F₁,G.center] at this
    exact (Nat.add_le_add_left (G.large h) k).trans this
  have Z:k+j≤L.card+M.card:=by
    apply le_trans _ (card_union_le L M)
    apply S
    intro w W
    rcases mem_union.mp W with Y|Y
    · exact mem_union_left _ (K Y)
    exact mem_union.mpr ((Q _ Y).imp_right And.right)
  have Z₁:k+j≤L.card+(outsideSet m f g A i B).card:=by
    apply le_trans _ (card_union_le L _)
    apply S
    intro w W
    rcases mem_union.mp W with Y|Y
    · exact mem_union_left _ (K Y)
    rcases Q _ Y with T|T
    · exact mem_union_left _ T
    obtain ⟨P₁,P₂,P₃⟩:=pocket_info Y
    exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr P₁,P₂,T.1,by rw [P₃];exact J⟩)
  have Z₂:=G.bill _ R _ X C _ X C
  have Z₃:=G.upper _ R _ X C
  have Z₄:=G.narrow
  unfold L M at *
  omega

theorem matched (H:Lip 3 z) (P:PartialPrefix 3 (m+1) d z f A) (X:x<3^m)
    (C:f (put i x)=A) (b:ℕ):
    let B:=tint 3 d z (put i x)
    (outsideSet m f (tint 3 d z) A i B).card+3*need m b (d+1) (child z i) x≤
      need (m+1) b (d+1) z (put i x):=by
  intro B
  let v:=mark d z f A B
  have V:v (put i x)=0:=(marked _ _ _ _ _ _).mpr ⟨C,rfl⟩
  have K:=price_step H (nested P B) (i:=i) X V b
  let W:=(range (3^(m+1))).filter (fun w=>v w=0)
  let U:=pocket m v 0 i
  let E:=outsideSet m f (tint 3 d z) A i B
  have J:U ∪ E⊆W:=by
    intro w Y
    rcases mem_union.mp Y with Z|Z
    · obtain ⟨X₁,T,_⟩:=pocket_info Z
      exact mem_filter.mpr ⟨mem_range.mpr X₁,T⟩
    obtain ⟨X₁,T,Z₁,_⟩:=mem_filter.mp Z
    exact mem_filter.mpr ⟨X₁,(marked _ _ _ _ _ _).mpr ⟨T,Z₁⟩⟩
  have D:Disjoint U E:=disjoint_left.mpr fun _ X₁ Z=>
    (mem_filter.mp Z).2.2.2 (pocket_info X₁).2.2
  have O:W.card+3*need m b (d+1) (child z i) x≤U.card+need (m+1) b (d+1) z (put i x):=by
    unfold U;rw [pocket_size];exact K
  have L:=card_le_card J
  rw [card_union_of_disjoint D] at L
  change E.card+_≤_
  omega

end Torus.Pencil.Arbor.Depth.Shoal
