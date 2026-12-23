import TorusFiveArborBranchRayPrismDirect
namespace Torus.Pencil.Arbor.Depth.BranchRay.Prism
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


theorem Scene.third (G:Scene z g A B C) (i:F):
    ∃x<3^3,g x=C ∧ (x:F)=i:=by
  have K:0<groupSize 3 2 (g ∘ put i) C:=by
    change 0<matrix g 2 i C;rw [(G.count i).2.2];decide
  obtain ⟨u,U⟩:=card_pos.mp K
  obtain ⟨Y,L⟩:=mem_filter.mp U
  exact ⟨_,put_lt i (mem_range.mp Y),L,put_cast _ _⟩

theorem Scene.uniform (G:Scene z g A B C) (I:i≠l)
    (U:Row g i A B C h) (V:Row g l B A C e):False:=by
  obtain ⟨o,O,J⟩:=(show ∀i l:F,i≠l → ∃o:F,o≠i ∧ o≠l by decide) i l I
  obtain ⟨x,X,C₀,E⟩:=G.third o
  have N:(x:F)≠i:=E.trans_ne O
  have L:(x:F)≠l:=E.trans_ne J
  obtain ⟨α,P⟩:=G.value
  obtain ⟨β,Q⟩:=G.swap.value
  obtain ⟨q,R,K,W⟩:=direct G P Q X C₀ N L I U (V.2.2 (e+1) (by simp))
  obtain ⟨p,_,D,Z⟩:=direct G P Q X C₀ N L I U (V.2.2 (e-1) (by simp))
  have M:=Sector.precise (edge (by rw [place_mod];exact N)) K D
  have S:=same_place R W (show Fits z x q β l (e-1) from change_slope (j:=0) (p:=3) (s:=2) (by simp) Z
    (by rw [←neg_sub,dvd_neg];exact M))
  exact (show ∀v:F,v+1≠v-1 by decide) e S

theorem Scene.orient (G:Scene z g A B C):
    (∃a:F→F,∀i:F,Row g i A B C (a i)) ∨ (∃a:F→F,∀i:F,Row g i B A C (a i)):=by
  rcases G.row 0 with ⟨h,H⟩|⟨h,H⟩
  · left
    have V (i:F):∃e:F,Row g i A B C e:=by
      by_cases K:i=0
      · subst i;exact ⟨h,H⟩
      exact (G.row i).resolve_right (fun ⟨_,E⟩=>G.uniform (Ne.symm K) H E)
    exact Classical.axiomOfChoice V
  right
  have V (i:F):∃e:F,Row g i B A C e:=by
    by_cases K:i=0
    · subst i;exact ⟨h,H⟩
    exact (G.row i).resolve_left (fun ⟨_,E⟩=>G.swap.uniform (Ne.symm K) H E)
  exact Classical.axiomOfChoice V

end Torus.Pencil.Arbor.Depth.BranchRay.Prism
