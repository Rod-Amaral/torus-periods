import TorusFiveArborBranchRayValeSpine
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


theorem Ridge.rise (G:Ridge z g)
    (Q:Spine (child (child z i) h) ((g ∘ put i) ∘ put h) A o l)
    (D:matrix g 4 i A≤3*matrix (g ∘ put i) 3 h A) (B:F):
    let n:=matrix (g ∘ put i) 3 h A
    let m:=matrix ((g ∘ put i) ∘ put h) 2 o A
    5*matrix g 4 i A+6*n+18*m≤216+2*matrix g 4 i B:=by
  have K:0<matrix (g ∘ put i) 3 h A:=by have :=G.pos i A;omega
  have L:PartialPrefix 3 4 6 (child z i) (g ∘ put i) A:=by
    apply Peak.gather (G.good.restrict i).lip (agree_digit (G.bank i).color A) Q.all K
    intro r R x X C
    have :=G.strict R X (i:=i) (A:=A) C
    change load 4 5 r (child z i) x<matrix (g ∘ put i) 3 h A
    omega
  have S (r:F) (R:r≠0) (x:ℕ) (X:x<3^3) (C:((g ∘ put i) ∘ put h) x=A):
      3*load 3 5 r (child (child z i) h) x<groupSize 3 3 ((g ∘ put i) ∘ put h) A:=by
    have V:=G.strict R (put_lt h X) (i:=i) (A:=A) C
    rw [load_step (G.good.restrict i).lip] at V
    unfold matrix at D
    change 3*(_+3*load 3 5 r (child (child z i) h) x)<groupSize 3 4 (g ∘ put i) A at V
    omega
  obtain ⟨y,Y,C,A₁⟩:=Q.bills S
  have W:=G.paid Y (i:=i) (h:=h) (A:=A) C B L
  dsimp only
  unfold matrix at A₁ W ⊢
  omega

theorem Ridge.limit (G:Ridge z g)
    (Q:Spine (child (child z i) h) ((g ∘ put i) ∘ put h) A o l)
    (D:matrix g 4 i A≤3*matrix (g ∘ put i) 3 h A):
    let n:=matrix (g ∘ put i) 3 h A
    let s:=matrix g 4 i A
    (12≤n → s≤24) ∧ (13≤n → s≤16) ∧ (14≤n → s≤14):=by
  have :=G.rise Q D A
  have :=Q.many
  have :=Q.third
  intro n s
  unfold n s
  unfold matrix at *
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Vale
