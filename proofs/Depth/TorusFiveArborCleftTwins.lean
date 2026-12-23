import TorusFiveArborCleftCross
namespace Torus.Pencil.Arbor.Depth.Cleft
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

theorem unique_exception (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (S:Solid 3 m (f ∘ put i) A) (V:¬Visible 3 m f i A):
    ∃l B:F,l≠i ∧ B≠A ∧ ∀h:F,∀y<3^m,f (put h y)=A ∨ (h=l ∧ f (put h y)=B):=by
  by_cases K:∃l:F,∃x<3^m,f (put l x)≠A
  · obtain ⟨l,x,X,D⟩:=K
    refine ⟨l,f (put l x),by rintro rfl;exact D (S _ X),D,?_⟩
    intro h y Y
    by_cases Q:f (put h y)=A
    · exact .inl Q
    exact .inr (intersection H T S V Y X Q D)
  push Not at K
  exact ⟨i+1,A+1,by simp,by simp,fun _ _ Y=>.inl (K _ _ Y)⟩

theorem two_blocks729 (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 4 ((f ∘ put i) ∘ put l) A):
    ∃h B:F,h≠l ∧ B≠A ∧ ∀j:F,∀y<81,
      f (put i (put j y))=A ∨ (j=h ∧ f (put i (put j y))=B):=
  unique_exception (H.restrict i) (T.down H.lip i) S (no_visibility729 H T S)

theorem second (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (S:Solid 3 4 ((f ∘ put i) ∘ put l) A):
    ∃h:F,h≠l ∧ Solid 3 4 ((f ∘ put i) ∘ put h) A:=by
  obtain ⟨j,B,J,_,K⟩:=two_blocks729 H T S
  obtain ⟨h,X,Y⟩:=Torus.Pencil.Trio.other J
  exact ⟨h,X,fun _ U=>(K _ _ U).resolve_right (fun P=>Y P.1)⟩

end Torus.Pencil.Arbor.Depth.Cleft
