import TorusFiveArborBranchRayValeFlat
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


structure Bank (z:ℕ→ℤ) (g:ℕ→F):Prop where
  good:Feasible 3 4 12 z
  color:Tint 3 4 4 z g
  budget:Flow.Budget 3 3 3 4 5 z

theorem Bank.basin (G:Bank z g) (i:F):Basin (child z i) (g ∘ put i):=
  Summit.basin G.good G.budget G.color i

theorem Bank.upper (G:Bank z g) (i A:F):matrix g 3 i A≤14:=by
  have K:=(Zebra.minimum (G.basin i)).2
  simp only [High,Zebra.col] at K
  rcases Torus.Pencil.Trio.cases3 A with rfl|rfl|rfl <;>omega

theorem Bank.cell (G:Bank z g) (D:13≤matrix g 3 i A)
    (Q:∀r:F,r≠0→13≤Matrix.rays (matrix g 3) i A r):
    Zebra.Cell (child z i) (g ∘ put i) A 1:=by
  refine ⟨G.basin i,show 12≤matrix g 3 i A by omega,one_ne_zero,?_,?_⟩
  · intro x X C
    have V:=Peak.limit G.good G.color one_ne_zero X (i:=i) (A:=A) C
    have :=Q 1 one_ne_zero
    norm_num only [Nat.reducePow] at V
    change 3*load 3 4 1 (child z i) x<matrix g 3 i A
    omega
  intro x X C
  have V:=Peak.limit G.good G.color (neg_ne_zero.mpr one_ne_zero) X (i:=i) (A:=A) C
  have :=Q _ (neg_ne_zero.mpr one_ne_zero)
  norm_num only [Nat.reducePow] at V
  omega

theorem Bank.toll (G:Bank z g) (X:x<3^4)
    (N:0<matrix g 3 i A) (r:F):
    Matrix.rays (matrix g 3) i A r ≤ Flow.toll 3 4 z x 4 r:=by
  obtain ⟨y,Y,U⟩:=Peak.hit G.good.lip G.color N r
  exact U.trans (toll_ge Y (prefix_tint G.color x X y Y) r)

theorem Bank.spent (G:Bank z g) (X:x<3^3) (C:g (put i x)=A):
    Flow.toll 3 4 z (put i x) 4 1+Flow.toll 3 4 z (put i x) 4 2+groupSize 3 4 g A+
      3*need 3 2 5 (child z i) x≤135+matrix g 3 i A:=by
  have J:=G.budget.three (put_lt i X)
  rw [flow_parts] at J
  have D:=price_step G.good.lip (agree_digit G.color A) (i:=i) X C 2
  norm_num only [Nat.reducePow,Nat.reduceAdd,Nat.reduceMul] at J D
  unfold matrix
  omega

theorem Bank.occupied (G:Bank z g) (A:F) (R:r≠0)
    (W:∀i:F,0<matrix g 3 i B) (N:A≠B) (Q:14≤matrix g 3 0 A)
    (X:x<3^4):14≤Flow.toll 3 4 z x 4 r:=by
  rcases (show ∀A B r:F,A≠B → r≠0 → B+r=A ∨ B-r=A by decide) A B r N R with E|E
  · have L:=G.toll X (W 2) r
    rw [Matrix.rays,E,show (2:F)+1=0 by decide] at L
    omega
  have L:=G.toll X (W 1) r
  rw [Matrix.rays,E,sub_self] at L
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Vale
