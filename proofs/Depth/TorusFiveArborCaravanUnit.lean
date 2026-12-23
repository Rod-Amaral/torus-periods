import TorusFiveArborCaravanRays
namespace Torus.Pencil.Arbor.Depth.Caravan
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

theorem projected (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (X:x∈box f A i) (I:i≠l) (D:B-A=r*(l-i)) (R:r≠0)
    (K:4≤matrix f 2 l B):2≤(shadows z x r (box f B l)).card:=by
  let W:=shadows z x r (box f B l)
  have L (q:ℕ) (Q:q∈W):(arc z x q (box f B l)).card≤3:=
    piece H X I (filter_subset _ _) (((mem_filter.mp (mem_filter.mp Q).1).2).trans_ne R)
      (fun _ Y=>(mem_filter.mp Y).2)
  have V:=(visible T X I D).trans (sum_le_sum L)
  rw [sum_const,smul_eq_mul] at V
  omega

theorem join_bound (H:Feasible 3 3 n z) (X:x∈box f A i)
    (I:i≠l) (J:i≠h) (N:l≠h) (R:(q:F)≠0):
    (arc z x q (box f B l)).card+(arc z x q (box f C₀ h)).card≤3:=by
  have U:Disjoint (arc z x q (box f B l)) (arc z x q (box f C₀ h)):=by
    apply disjoint_left.mpr
    intro w W M
    have :=(pocket_info (mem_filter.mp W).1).2.2
    exact N (this.symm.trans (pocket_info (mem_filter.mp M).1).2.2)
  rw [←card_union_of_disjoint U]
  apply Chord.slots H (pocket_info X).1 R (a:=1) (d:=2)
  intro w W
  rcases mem_union.mp W with U|U
  · obtain ⟨U,P⟩:=mem_filter.mp U
    exact ⟨(pocket_info U).1,different X U I,P⟩
  obtain ⟨U,P⟩:=mem_filter.mp U
  exact ⟨(pocket_info U).1,different X U J,P⟩

theorem forbid (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:r≠0) (D:B-A=r*(l-i)) (E:C₀-A=r*(h-i))
    (W:U₁⊆box f A i) (L:U₁.card=3)
    (M:∀x∈U₁,∀y∈U₁,∀q:ℕ,Chord.Near 2 2 q z x y)
    (V:4≤matrix f 2 l B) (Y:4≤matrix f 2 h C₀):False:=by
  obtain ⟨x,X⟩:=card_pos.mp (by omega:0<U₁.card)
  have P:=projected H T (W X) I D R V
  have Q:=projected H T (W X) J E R Y
  have G:Disjoint (shadows z x r (box f B l)) (shadows z x r (box f C₀ h)):=by
    apply disjoint_left.mpr
    intro q U F₁
    obtain ⟨N,y,Y₁⟩:=mem_filter.mp U
    obtain ⟨_,w,Z⟩:=mem_filter.mp F₁
    obtain ⟨Y₁,Y₂⟩:=mem_filter.mp Y₁
    obtain ⟨Z,Z₁⟩:=mem_filter.mp Z
    have B₁:=join_bound (B:=A) (C₀:=C₀) H Y₁ I.symm K J ((mem_filter.mp N).2.trans_ne R)
    have E₁:U₁⊆arc z y q (box f A i):=fun t V=>mem_filter.mpr ⟨W V,Y₂.flip.follow (M x X t V q)⟩
    have B₂:0<(arc z y q (box f C₀ h)).card:=card_pos.mpr
      ⟨w,mem_filter.mpr ⟨Z,Y₂.flip.follow Z₁⟩⟩
    have :=card_le_card E₁
    omega
  have U:=(card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)) :
    (shadows z x r (box f B l) ∪ shadows z x r (box f C₀ h)).card≤(Chord.rays 1 r).card)
  rw [card_union_of_disjoint G,Chord.rays_card] at U
  omega

end Torus.Pencil.Arbor.Depth.Caravan
