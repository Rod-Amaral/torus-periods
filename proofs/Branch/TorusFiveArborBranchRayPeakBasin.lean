import TorusFiveArborBranchRayRimClass
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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


structure Basin (z:ℕ→ℤ) (g:ℕ→F):Prop where
  good:Feasible 3 3 11 z
  color:Tint 3 3 3 z g
  low:∀y<3^3,need 3 3 4 z y≤27

def Mixed (g:ℕ→F):Prop:=∀u:F,¬Solid 3 3 g u

theorem drop_room (H:Lip 3 z) (L:Room 3 (m+1) d z) (i:F):
    Room 3 m d (child z i):=by
  obtain ⟨r,R,V⟩:=L
  refine ⟨r,R,fun x X=>?_⟩
  have P:=V _ (put_lt i X)
  rw [load_step H,pow_succ'] at P
  omega

theorem mono (H:Feasible 3 1 9 z) (P:Prefix 3 1 d z) (V:Room 3 0 d z):
    Prefix 3 1 (d+1) z:=by
  obtain ⟨r,R,V⟩:=V
  have S:=prefixSilent H P R (fun x X=>by have:=V x X;norm_num at this;exact this)
  exact fun u U v Y=>S.decide_more (by decide) H 0 u U v Y (by simp)

theorem triple (H:Feasible 3 1 9 z) (P:Prefix 3 1 3 z) (V:Room 3 0 3 z):
    ∃y<3^1,3≤need 1 3 4 z y:=by
  let f:ℕ→F:=fun _=>0
  have K:Gain 1 4 z f 0:=⟨fun _ X _ _ Y _=>mono H P V _ X _ Y,fun _=>trivial⟩
  have S:Solid 3 1 f 0:=fun _ _=>rfl
  obtain ⟨y,Y,_,D⟩:=Reserve.start (k:=0) (b:=3) H K S
  norm_num [penalty] at D
  exact ⟨_,Y,by omega⟩

theorem beyond_nine (M:Mixed g) (S:Solid 3 2 (g ∘ put i) A):Beyond 3 2 g i A:=by
  by_contra K
  unfold Beyond at K
  push Not at K
  apply M A
  intro u U
  obtain ⟨j,v,V,rfl⟩:=breakdown U
  by_cases L:j=i
  · subst j;exact S _ V
  exact K j L v V

theorem beyond_three (P:¬Solid 3 2 g A) (S:Solid 3 1 (g ∘ put i) A):Beyond 3 1 g i A:=by
  by_contra K
  unfold Beyond at K
  push Not at K
  apply P
  intro u U
  obtain ⟨j,v,V,rfl⟩:=breakdown U
  by_cases L:j=i
  · subst j;exact S _ V
  exact K j L v V

theorem Basin.mixed_nine (G:Basin z g) (M:Mixed g) (S:Solid 3 2 (g ∘ put i) A):
    Room 3 1 3 (child z i):=by
  obtain ⟨l,L,y,Y,N⟩:=beyond_nine M S
  exact (G.color.open_at G.good L Y N).fill S

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
