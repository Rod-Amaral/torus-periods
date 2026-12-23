import TorusFiveArborScreenShape
namespace Torus.Pencil.Arbor.Depth.Screen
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

structure Tight (z:ℕ→ℤ) (g:ℕ→F) (A:F):Prop where
  basin:Basin z g
  large:groupSize 3 3 g A=12
  light:∀r:F,r≠0→∀x<3^3,g x=A →load 3 4 r z x≤4
  short:∀x<3^3,g x=A →need 3 2 5 z x≤21

theorem Panel.peak (G:Panel z g) (i:F) (R:r≠0):24≤Zebra.peak (matrix g 3) i r:=by
  obtain ⟨_,_,u,_,_,_,K⟩:=G.positions
  have E:24≤Zebra.hit (matrix g 3) i u r:=by
    have :=(K i).2.2
    have :=G.rays i u R
    unfold Zebra.hit
    split <;>omega
  simp only [Zebra.peak,Zebra.top]
  rcases Torus.Pencil.Trio.cases3 u with rfl|rfl|rfl <;>omega

theorem Panel.tight (G:Panel z g) (D:matrix g 3 i A=12):
    Tight (child z i) (g ∘ put i) A:=by
  refine ⟨G.basin i,D,fun _ R _ X C=>G.light D R X C,?_⟩
  intro x X C
  have W:=G.spent X (i:=i) (A:=A) C
  have T:sumcol (matrix g 3) A=36:=by
    rw [G.repeat i] at D
    unfold sumcol
    rw [G.repeat 1,G.repeat 2,D]
  have :=G.peak i one_ne_zero
  have :=G.peak i (by decide:(2:F)≠0)
  omega

theorem Tight.bound (G:Tight z g A) (R:r≠0) (X:x<3^2) (C:g (put i x)=A):
    load 2 4 r (child z i) x<2:=by
  have K:=G.light _ R _ (put_lt i X) C
  rw [load_step G.basin.good.lip] at K
  omega

theorem Tight.rise (G:Tight z g A) (D:4≤matrix g 2 i A)
    (P:Peak.Both (matrix g 2) i A) (T:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A):
    PartialPrefix 3 2 5 (child z i) (g ∘ put i) A:=by
  obtain ⟨j,J,V⟩:=(G.basin.table (Summit.mixed G.basin) i).2.2 _ D
  have H:=G.basin.good.restrict i
  have K:=G.basin.grow P V
  have F₁:groupSize 3 1 ((g ∘ put i) ∘ put j) A=2:=J
  apply Peak.gather H.lip T K (by omega)
  intro r' R x X C
  rw [F₁];exact G.bound R X (i:=i) C

theorem Tight.pick (G:Tight z g A):
    ∃i:F,4≤matrix g 2 i A ∧ Peak.Both (matrix g 2) i A ∧
        PartialPrefix 3 2 5 (child z i) (g ∘ put i) A:=by
  have U:=Zebra.minimum G.basin
  obtain ⟨i,D,_,P,T⟩:=G.basin.pick (Summit.mixed G.basin) (by omega) (A:=A) (by rw [G.large];decide)
  exact ⟨_,D,P,G.rise D P T⟩

theorem Tight.varies (G:Tight z g A):¬PartialPrefix 3 3 5 z g A:=by
  intro Z
  obtain ⟨i,D,_,T⟩:=G.pick
  obtain ⟨j,J,_⟩:=(G.basin.table (Summit.mixed G.basin) i).2.2 _ D
  have H:=G.basin.good.restrict i
  have U₃:PartialPrefix 3 1 5 (child (child z i) j) ((g ∘ put i) ∘ put j) A:=
    trio_push H.lip T (fun _ R _ X C=>(G.bound R X C).trans (by decide)) _
  obtain ⟨y,Y,C,A₁⟩:=first_bill (H.restrict j).lip U₃ J
  have D₁:=price_step H.lip T (i:=j) Y C 2
  have D₂:=price_step G.basin.good.lip Z (i:=i) (put_lt j Y) C 2
  have :=G.short _ (put_lt i (put_lt j Y)) C
  have V:=G.large
  unfold matrix at J D
  norm_num only [Nat.reduceAdd] at D₁ D₂
  omega


end Torus.Pencil.Arbor.Depth.Screen
