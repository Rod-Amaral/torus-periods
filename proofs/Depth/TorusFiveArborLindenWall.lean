import TorusFiveArborCypressConclusion
namespace Torus.Pencil.Arbor.Depth.Linden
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
open Torus.Pencil.Arbor.Depth.Fibre
open Torus.Pencil.Arbor.Depth.Wave
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.Pillar
variable {C₀ C₁ : F}
open Torus.Pencil.Arbor.Depth.Cypress

structure Wing (z:ℕ→ℤ) (f:ℕ→F):Prop where
  good:Feasible 3 5 13 z
  initial:Quiet 3 5 z
  tint:Tint 3 5 2 z f

theorem side (G:Cypress.Span z i l) (T:Active (root 3 z)):Wing (child z i) (paint z i):=
  ⟨G.good.restrict i,no_second G.good.lip G.good.free T i,G.colors⟩

theorem Wing.row (G:Wing z f) (i l:F):
    Solid 3 3 ((f ∘ put i) ∘ put l) (f (put i (put l 0))):=by
  intro x X
  have Y:0<3^3:=by decide
  apply (G.tint.diff (put_lt i (put_lt l X)) (put_lt i (put_lt l Y))).mpr
  rw [cut_diff G.good.lip G.initial (put_lt i (put_lt l X)) (put_lt i (put_lt l Y)),
    pow_succ' _ 2]
  apply mul_dvd_mul_left
  apply cut_lip G.good.lip G.initial
  rw [dx,dx,pow_two,←mul_assoc]
  exact dvd_mul_right _ _

theorem Wing.always (G:Wing z f) (h:F):
    ∃A i l:F,l≠i ∧ Solid 3 3 ((f ∘ put h) ∘ put i) A ∧ Solid 3 3 ((f ∘ put h) ∘ put l) A:=by
  let g:= f ∘ put h
  let a:=g (put (0:F) 0)
  let b:=g (put (1:F) 0)
  let c:=g (put (-1:F) 0)
  have V:Solid 3 3 (g ∘ put 0) a:=G.row h 0
  have W:Solid 3 3 (g ∘ put 1) b:=G.row h 1
  have U:Solid 3 3 (g ∘ put (-1)) c:=G.row h (-1)
  by_cases L:b=a
  · exact ⟨a,0,1,by decide,V,L ▸ W⟩
  by_cases P:c=a
  · exact ⟨a,0,-1,by decide,V,P ▸ U⟩
  by_cases Q:c=b
  · exact ⟨b,1,-1,by decide,W,Q ▸ U⟩
  exfalso
  have J:0<Matrix.matrix g 3 0 a:=by
    unfold Matrix.matrix
    rw [full_size V]
    decide
  have E:=Matrix.rays_bound (G.good.restrict h) (G.tint.down G.good.lip h) J (sub_ne_zero.mpr L)
  have K:a-(b-a)=c:=(show ∀a b c:F,b ≠ a → c ≠ a → c ≠ b → a-(b-a)=c by decide) a b c L P Q
  unfold Matrix.rays Matrix.matrix at E
  change groupSize 3 3 (g ∘ put (0+1)) (a+(b-a))+groupSize 3 3 (g ∘ put (0-1)) (a-(b-a))≤3^3 at E
  rw [zero_add,zero_sub,add_sub_cancel,K,full_size W,full_size U] at E
  omega

theorem Wing.heavy (G:Wing z f) (h:F):∃A:F,54≤Matrix.matrix f 4 h A:=by
  obtain ⟨A,i,l,N,V,B⟩:=G.always h
  refine ⟨A,?_⟩
  unfold Matrix.matrix
  rw [row_sum (i:=i) 3 _ A (sub_ne_zero.mpr N).symm,add_sub_cancel,full_size V,full_size B]
  omega


end Torus.Pencil.Arbor.Depth.Linden
