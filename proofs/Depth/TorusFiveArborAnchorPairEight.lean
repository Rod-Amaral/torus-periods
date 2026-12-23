import TorusFiveArborAnchorPairCut
import TorusFiveArborGroupThree
namespace Torus.Pencil.Arbor.Depth.AnchorPair
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t m j q r e : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h ρ σ A B : F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
variable {c s t₀ r₀ e₀ L R C D G V W X Y Z : F}
open Torus.Chain.Canopy Torus.Chain.Canopy.Last
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Orders
variable {α β γ ξ η δ : F}

open Torus.Pencil.Fuse.Arbor

def Nearly (z:ℕ→ℤ) (i:F) :=
  ∃ h t:F, ∃ a:ℤ, ∀ k s:F, (k,s)≠(h,t) → ∀x<27,
    z (put i (put k (put s x))) ≡ a [ZMOD (3:ℤ)^4]

theorem sparseRow (A:3≤a) (H:Feasible 3 (a+2) (2*(a+2)+2) z)
    (Q:¬Active (root 3 z)) (N:∀k:F,k≠h → ¬Varies z k) : EightCells a z := by
  apply isolatedRow (A:=a) (n:=2*(a+2)+1) (i:=h) (by omega) H _ Q N
  have K:=Torus.Pencil.Fuse.Arbor.ternaryLower (A:=a+1) (by omega)
  omega

theorem Pair.eight (T:Pair z i l)
    (Q:∃h:F,∀k:F,k≠h → ∀α β:F,label z i k α=label z i k β) : Nearly z i := by
  obtain ⟨h,Q⟩:=Q
  obtain ⟨c,t,a,B₀⟩:=sparseRow (a:=3) (h:=h) (by decide) T.small T.first
    (fun k N=>T.constantPart (Q k N))
  let w:=nextGraph 3 5 z i
  refine ⟨c,t,z (put i 0) + (3:ℤ)^2*(a-w 0),?_⟩
  intro k s N x P
  have V₀:=B₀ k s N x P
  have E:=T.reduce (x:=0) (by decide) (put_lt k (put_lt s (show x<3^3 from P)))
  rw [Int.modEq_iff_dvd]
  rw [Int.modEq_iff_dvd] at V₀
  obtain ⟨r,R₀⟩:=V₀
  refine ⟨r,?_⟩
  unfold w
  linear_combination 9*R₀-E

theorem twoHundredSixteen (H:Feasible 3 6 14 z) (M:Active (root 3 z)) (N:l≠i)
    (E:root 3 z l=root 3 z i) : Nearly z i ∨ Nearly z l := by
  have T:=initial H M N E
  obtain ⟨r,L₀,Q⟩:=row729 H M N E
  rcases L₀ with rfl|rfl
  · exact Or.inl (T.eight Q)
  exact Or.inr (T.flip.eight Q)

end

end Torus.Pencil.Arbor.Depth.AnchorPair
