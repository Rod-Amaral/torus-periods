import TorusFiveArborBranchRayZebraRead
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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


structure Cell (z:ℕ→ℤ) (g:ℕ→F) (A r:F):Prop where
  basin:Basin z g
  large:12≤groupSize 3 3 g A
  sign:r≠0
  strict:∀x<3^3,g x=A → 3*load 3 4 r z x<groupSize 3 3 g A
  weak:∀x<3^3,g x=A → load 3 4 (-r) z x≤4

theorem Cell.light (G:Cell z g A r) (R:r'≠0) (X:x<3^3) (C:g x=A):
    load 3 4 r' z x≤4:=by
  rcases (show ∀r ρ:F,r≠0 → ρ≠0 → ρ=r ∨ ρ= -r by decide) r r' G.sign R with rfl|rfl
  · have K:=G.strict x X C
    have :=(minimum G.basin).2
    rw [matrix_sum g 2] at K
    unfold High at this
    rcases Torus.Pencil.Trio.cases3 A with rfl|rfl|rfl <;>omega
  exact G.weak x X C

theorem Cell.bound (G:Cell z g A r) (R:r'≠0) (X:x<3^2) (C:g (put i x)=A):
    load 2 4 r' (child z i) x<2:=by
  have K:=G.light R (put_lt i X) C
  rw [load_step G.basin.good.lip] at K
  omega

theorem Cell.pick (G:Cell z g A r):
    ∃i:F,4≤matrix g 2 i A ∧ groupSize 3 3 g A≤3*matrix g 2 i A ∧
      Peak.Both (matrix g 2) i A ∧ PartialPrefix 3 2 4 (child z i) (g ∘ put i) A ∧
      (matrix g 2 i A=4 → ∀j:F,matrix g 2 j A=4):=by
  have E:=G.large
  have W:High (matrix g 2)≤14:=(minimum G.basin).2
  obtain ⟨i,D,K,P,T⟩:=G.basin.pick (mixed G.basin) (by omega) (A:=A) (by omega)
  by_cases L:matrix g 2 i A=4
  · have U:sumcol (matrix g 2) A=12:=by rw [←matrix_sum];norm_num only [Nat.reduceAdd];omega
    rcases rich G.basin A U with Q|⟨j,J,H⟩
    · exact ⟨i,D,K,P,T,fun _ l=>(Q l).1⟩
    have Q:Peak.Both (matrix g 2) j A:=by
      obtain ⟨v,V,B|B⟩:=H
      · exact Peak.power B V
      unfold Gate at B;omega
    exact ⟨j,by omega,by omega,Q,warm G.basin (by omega) H,fun L=>(by omega)⟩
  exact ⟨i,D,K,P,T,fun V=>(L V).elim⟩

theorem Cell.aligned (G:Cell z g A r):PartialPrefix 3 3 5 z g A:=by
  obtain ⟨i,D,_,_,T,P⟩:=G.pick
  by_cases K:matrix g 2 i A=4
  · apply Zebra.gather G.basin.good.lip G.basin.color T (by omega)
      (fun j=>by rw [P K j,K]) G.sign
    intro x X C
    have :=G.large;have :=G.weak _ X C
    refine ⟨G.strict _ X C,?_⟩
    norm_num only [Nat.reduceAdd];omega
  unfold matrix at D K
  apply Peak.gather G.basin.good.lip (agree_digit G.basin.color A) T (by omega)
  intro r' R x X C
  have :=G.light R X C
  norm_num only [Nat.reduceAdd]
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
