import TorusFiveArborConfluenceProjection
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

theorem incline (G:Bank z g) (U:∀l:F,matrix (g ∘ put i) 2 l A=4)
    (R:r≠0) (L:16≤Matrix.rays (matrix g 3) i A r)
    (X:x<3^3) (C:g (put i x)=A) (Y:y<3^3) (V:g (put i y)=A):
    let c:=tint 3 4 (child z i)
    c y=c x ∨ c y-c x=(-r)*((y:F)-x):=by
  intro c
  by_cases J:(y:F)=x
  · exact .inl (bright (G.basin i) U X C Y V J)
  have Q:=Peak.limit G.good G.color R (i:=i) X C
  have P:=Zebra.track_load (G.color.down G.good.lip i) X C r
  have K:c y-c x≠r*((y:F)-x):=by
    intro E
    have B:pocket 2 (g ∘ put i) A (y:F) ⊆track 2 (g ∘ put i) c A r x:=by
      intro w W
      obtain ⟨W₁,W₂,W₃⟩:=pocket_info W
      have T:c w=c y:=bright (G.basin i) U Y V W₁ W₂ W₃
      exact mem_filter.mpr ⟨mem_range.mpr W₁,W₂,by rw [W₃];exact J,by rw [T,W₃,E]⟩
    have M:=card_le_card B
    rw [pocket_size,U] at M
    unfold c at M
    norm_num only [Nat.reducePow,Nat.reduceAdd] at Q P
    omega
  by_cases E:c y=c x
  · exact .inl E
  let s:=(c y-c x)/((y:F)-x)
  have M:s≠0:=div_ne_zero (sub_ne_zero.mpr E) (sub_ne_zero.mpr J)
  have V₁:=div_mul_cancel₀ (c y-c x) (sub_ne_zero.mpr J)
  rcases (show ∀r s:F,r≠0 → s≠0 → s=r ∨ s= -r by decide) r s R M with W|W
  · exact (K ((congrArg (fun t:F=>t*((y:F)-x)) W.symm).trans V₁).symm).elim
  exact .inr ((congrArg (fun t:F=>t*((y:F)-x)) W.symm).trans V₁).symm

theorem gate12 (G:Bank z g) (D:matrix g 3 i A=12)
    (Q:∀l:F,matrix (g ∘ put i) 2 l A=4) (P:Peak.Both (matrix g 3) i A)
    (R:r≠0) (L:16≤Matrix.rays (matrix g 3) i A r):
    PartialPrefix 3 3 5 (child z i) (g ∘ put i) A:=by
  intro x X C y Y V
  have T:=G.color.down G.good.lip i
  apply equal_tint ((T.diff X Y).mp (C.trans V.symm))
  let c:=tint 3 4 (child z i)
  by_contra K
  have E:c y-c x=(-r)*((y:F)-x):=(incline G Q R L X C Y V).resolve_left K
  have J (v:ℕ) (W:v<3^3) (U:g (put i v)=A):c v-c x=(-r)*((v:F)-x):=by
    rcases incline G Q R L X C W U with F₁|F₁
    · rcases incline G Q R L Y V W U with F₂|F₂
      · exact (K (F₂.symm.trans F₁)).elim
      change c v-c y=_ at F₂
      linear_combination E+F₂
    exact F₁
  apply over27 G (by omega:10≤matrix g 3 i A) P (neg_ne_zero.mpr R)
  intro u U B v W M
  change c v-c u=_
  linear_combination J v W M - J u U B

end Torus.Pencil.Arbor.Depth.Confluence
