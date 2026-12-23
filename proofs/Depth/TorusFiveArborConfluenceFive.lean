import TorusFiveArborConfluenceSame
namespace Torus.Pencil.Arbor.Depth.Confluence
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

theorem full_pair (G:Basin z g) (P:Peak.Both (matrix g 2) i A)
    (Q:Peak.Both (matrix (g ∘ put i) 1) h A)
    (U:∀r:F,r≠0 → ∀x<3^2,g (put i x)=A → load 2 4 r (child z i) x<3):
    PartialPrefix 3 1 5 (child (child z i) h) ((g ∘ put i) ∘ put h) A:=by
  apply Peak.raise (G.grow P Q)
  intro r R x X C
  have E:=U r R _ (put_lt h X) C
  rw [load_step (G.good.restrict i).lip] at E
  omega

theorem five (G:Basin z g) (P:Peak.Both (matrix g 2) i A)
    (T:PartialPrefix 3 2 4 (child z i) (g ∘ put i) A) (D:matrix g 2 i A=5)
    (H:13≤groupSize 3 3 g A)
    (U:∀r:F,r≠0 → ∀x<3^2,g (put i x)=A → load 2 4 r (child z i) x<3):
    PartialPrefix 3 2 5 (child z i) (g ∘ put i) A ∧
    ∃y<3^2,g (put i y)=A ∧ 6≤need 2 2 5 (child z i) y:=by
  have M:=G.table (Summit.mixed G) i
  obtain ⟨j,J,V⟩:=M.2.2 _ (by omega:4≤matrix g 2 i A)
  have Z:=full_pair G P V U
  have W:=G.good.restrict i
  obtain ⟨x,X,C,B⟩:=first_bill (W.restrict j).lip Z J
  have Y:=put_lt j X
  have Q (l:F):1≤groupSize 3 1 ((g ∘ put i) ∘ put l) A:=by
    have :=M.2.1 (l+1) A
    have :=M.2.1 (l-1) A
    have D₁:=D
    unfold matrix at *
    rw [row_sum (i:=l) 1 _ _ zero_ne_one] at D₁
    omega
  have K:=price_step G.good.lip (agree_digit G.color A) (i:=i) Y C 3
  have L:=G.low _ (put_lt i Y)
  unfold matrix at D J
  norm_num only [Nat.reduceAdd] at K
  have F₁:PartialPrefix 3 2 5 (child z i) (g ∘ put i) A:=
    gather W.lip T (i:=j) (G.grow P V) X C J (by decide:1<2) Q U B
      (by norm_num only [Nat.reduceAdd,Nat.reduceMul];omega)
  have E:=price_step W.lip F₁ (i:=j) X C 2
  norm_num only [Nat.reduceAdd] at E
  exact ⟨F₁,_,Y,C,by omega⟩

end Torus.Pencil.Arbor.Depth.Confluence
