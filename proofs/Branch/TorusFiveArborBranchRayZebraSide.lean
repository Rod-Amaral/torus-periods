import TorusFiveArborBranchRayZebraBill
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


structure Side (z:ℕ→ℤ) (g:ℕ→F) (r:F):Prop where
  good:Feasible 3 4 12 z
  color:Tint 3 4 4 z g
  budget:Flow.Budget 3 3 3 4 5 z
  sign:r≠0
  edge:∀x<3^4,load 4 4 r z x<27
  flat:∀u:F,Matrix.diagonal (matrix g 3) u r=27

theorem Side.basin (G:Side z g r) (i:F):Basin (child z i) (g ∘ put i):=
  Summit.basin G.good G.budget G.color i

theorem Side.ray (G:Side z g r) (h u:F):
    matrix g 3 h u+Matrix.rays (matrix g 3) h u r=27:=by
  let M:=matrix g 3
  have K:=G.flat
  change M h u+Matrix.rays M h u r=27
  change ∀u:F,Matrix.diagonal M u r=27 at K
  unfold Matrix.diagonal at K
  unfold Matrix.rays
  have P:∀v w:F,v+w+w=v-w:=by decide
  have Q:∀v w:F,v-w-w=v+w:=by decide
  rcases Torus.Pencil.Trio.cases3 h with rfl|rfl|rfl
  · rw [zero_add,show (0:F)-1=2 by decide,←add_assoc];exact K u
  · rw [sub_self,show (1:F)+1=2 by decide]
    have :=K (u-r)
    rw [sub_add_cancel,Q] at this
    omega
  rw [show (2:F)+1=0 by decide,show (2:F)-1=1 by decide]
  have :=K (u+r)
  rw [P,add_sub_cancel_right] at this
  omega

theorem Side.cell (G:Side z g r) (K:12≤matrix g 3 i A)
    (Q:13≤Matrix.rays (matrix g 3) i A (-r)):
    Cell (child z i) (g ∘ put i) A r:=by
  refine ⟨G.basin i,K,G.sign,?_,?_⟩
  · intro x X C
    have V:=G.edge _ (put_lt i X)
    rw [load_step G.good.lip] at V
    have D:Matrix.rays (matrix g 3) i A r≤cross 3 4 r z i x:=cross_two G.color X C r
    have :=G.ray i A
    change 3*load 3 4 r (child z i) x<matrix g 3 i A
    omega
  intro x X C
  have D:=Peak.limit G.good G.color (neg_ne_zero.mpr G.sign) X (i:=i) (A:=A) C
  norm_num only [Nat.reducePow] at D
  omega

theorem Side.little (G:Side z g r) (i:F):peak (matrix g 3) i (-r)≤27:=by
  have K (u:F):Zebra.hit (matrix g 3) i u (-r)≤27:=by
    unfold hit;split
    · decide
    exact Matrix.rays_bound G.good G.color (by omega) (neg_ne_zero.mpr G.sign)
  exact max_le (K 0) (max_le (K 1) (K 2))

theorem Side.toll (G:Side z g r) (_R:r'≠0) (X:x<3^4) (i:F):
    peak (matrix g 3) i r'≤Flow.toll 3 4 z x 4 r':=by
  have K (u:F):Zebra.hit (matrix g 3) i u r'≤Flow.toll 3 4 z x 4 r':=by
    unfold hit;split
    · omega
    obtain ⟨y,Y,U⟩:=Peak.hit G.good.lip G.color (i:=i) (A:=u) (by omega) r'
    exact U.trans (toll_ge Y (prefix_tint G.color x X y Y) r')
  exact max_le (K 0) (max_le (K 1) (K 2))

end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
