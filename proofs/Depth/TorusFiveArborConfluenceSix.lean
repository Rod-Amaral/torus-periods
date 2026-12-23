import TorusFiveArborConfluenceGate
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

theorem four (G:Basin z g) (D:groupSize 3 3 g A=12)
    (Q:∀r:F,r≠0 → ∀x<3^3,g x=A → load 3 4 r z x<6)
    (U:∀x<3^3,g x=A → need 3 2 5 z x≤26):
    ∀j:F,matrix g 2 j A=4:=by
  rcases Zebra.rich G A ((matrix_sum _ 2 _).symm.trans D) with W|⟨j,J,H⟩
  · exact fun i=>(W i).1
  have P:Peak.Both (matrix g 2) j A:=by
    obtain ⟨v,V,B|B⟩:=H
    · exact Peak.power B V
    unfold Peak.Gate at B;omega
  have C:=Zebra.warm G (by omega:4≤matrix g 2 j A) H
  obtain ⟨l,L,B⟩:=(G.table (Summit.mixed G) j).2.2 _ (by omega:4≤matrix g 2 j A)
  have V (r:F) (R:r≠0) (x:ℕ) (X:x<3^2) (C:g (put j x)=A):load 2 4 r (child z j) x<2:=by
    have :=Q r R _ (put_lt j X) C
    rw [load_step G.good.lip] at this
    omega
  have K:=G.good.restrict j
  unfold matrix at J L
  have S:PartialPrefix 3 3 5 z g A:=by
    apply Peak.gather G.good.lip (agree_digit G.color A) C (by omega)
    rw [J];exact Q
  have O:PartialPrefix 3 2 5 (child z j) (g ∘ put j) A:=by
    apply Peak.gather K.lip C (G.grow P B) (by omega)
    rw [L];exact V
  have F₁:PartialPrefix 3 1 5 (child (child z j) l) ((g ∘ put j) ∘ put l) A:=
    full_pair G P B (fun r R x X Z=>(V r R x X Z).trans (by decide))
  obtain ⟨x,X,Y,A₁⟩:=first_bill (K.restrict l).lip F₁ L
  have D₁:=price_step K.lip O (i:=l) X Y 2
  have D₂:=price_step G.good.lip S (i:=j) (put_lt l X) Y 2
  have D₃:=U _ (put_lt j (put_lt l X)) Y
  norm_num only [Nat.reduceAdd] at D₁ D₂
  omega

theorem uniform12 (G:Bank z g) (D:matrix g 3 i A=12)
    (Q:∀l:F,matrix (g ∘ put i) 2 l A=4)
    (E:Peak.Both (matrix g 3) i A)
    (K:16≤Matrix.rays (matrix g 3) i A 1 ∨ 16≤Matrix.rays (matrix g 3) i A 2):
    PartialPrefix 3 3 5 (child z i) (g ∘ put i) A:=by
  rcases K with K|K
  · exact gate12 G D Q E one_ne_zero K
  exact gate12 G D Q E (by decide:(2:F)≠0) K

end Torus.Pencil.Arbor.Depth.Confluence
