import TorusFiveArborScreenSource
namespace Torus.Pencil.Arbor.Depth.Screen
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

theorem both_pairs (M:F→F→ℕ)
    (Q:∀j u:F,M j u≤2) (W:∀j:F,M j A+M j (A+1)+M j (A-1)=3)
    (S:M h A+M (h+1) A+M (h-1) A=4) (K:M h A=2) (D:M l A=2) (N:h≠l):
    Peak.Both M h A:=by
  have E:l=h+1 ∨ l=h-1:=(show ∀h l:F,h≠l → l=h+1 ∨ l=h-1 by decide) h l N
  have :=Q (h+1) (A+1);have :=Q (h+1) (A-1)
  have :=Q (h-1) (A+1);have :=Q (h-1) (A-1)
  have :=W (h+1);have :=W (h-1)
  unfold Peak.Both Matrix.rays
  rw [show A+2=A-1 from (show ∀A:F,A+2=A-1 by decide) A,
    show A-2=A+1 from (show ∀A:F,A-2=A+1 by decide) A]
  rcases E with rfl|rfl <;>omega

theorem uniform_trio (G:Basin z g) (D:matrix g 2 i A=4)
    (X:x<3^2) (C:g (put i x)=A) (Y:y<3^2) (V:g (put i y)=A) (L:(x:F)=y):
    tint 3 3 (child z i) x=tint 3 3 (child z i) y:=by
  by_cases N:x=y
  · rw [N]
  let f:=g ∘ put i
  let h:F:=(x:F)
  have P (w:ℕ) (W:w<3^2) (Q:g (put i w)=A) (I:(w:F)=h):w∈Matrix.setOf f A h:=by
    obtain ⟨j,u,U,rfl⟩:=breakdown W
    rw [put_cast] at I
    subst j
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr U,Q⟩,rfl⟩
  have X₁:=P x X C rfl
  have Y₁:=P y Y V L.symm
  have K:=G.table (Summit.mixed G) i
  have J:matrix f 1 h A=2:=by
    have Q:¬(Matrix.setOf f A h).card≤1:=fun U=>N (card_le_one.mp U _ X₁ _ Y₁)
    rw [Matrix.size] at Q
    have U:matrix f 1 h A≤2:=K.2.1 _ _
    omega
  have B:Peak.Both (matrix f 1) h A:=by
    obtain ⟨l,U,E⟩:=K.2.2 _ (le_of_eq D.symm)
    by_cases I:h=l
    · subst l;exact E
    apply both_pairs _ K.2.1 _ _ J U I
    · exact fun j=>three_labels (f ∘ put j) 1 A one_ne_zero
    have M:groupSize 3 2 f A=4:=D
    rw [row_sum (i:=h) 1 _ _ zero_ne_one,←add_assoc] at M
    exact M
  have H:=G.good.restrict i
  exact Peak.tone H.lip (Peak.pair_rise H (G.color.down G.good.lip i) B) Y₁ X₁

end Torus.Pencil.Arbor.Depth.Screen
