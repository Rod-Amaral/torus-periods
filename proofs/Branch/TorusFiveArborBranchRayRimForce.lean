import TorusFiveArborBranchRayRimSlide
namespace Torus.Pencil.Arbor.Depth.BranchRay.Rim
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

theorem must (G:Clan z f A B i l x) (O:Outside z f A)
    (D:Rows54 (Matrix.next z i) U₀ V E₀) (N:h≠i)
    (C:Closed z f A h o W) (K:6≤amt (child z h) (f ∘ put h) A o W):W=U₀:=by
  by_contra Z
  let r:=(U₀-W)/(i-h)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr (Ne.symm Z)) (sub_ne_zero.mpr N.symm)
  rw [←plate_size] at K
  obtain ⟨y,Y⟩:=card_pos.mp (lt_of_lt_of_le (by decide:0<6) K)
  obtain ⟨q,Q,T⟩:=O r R _ (plate_info Y).1 (plate_info Y).2.1
  have P (j:F):(plate z f A i j U₀).card=5:=(plate_count G j U₀).trans (D.five j)
  obtain ⟨w,W₁⟩:=card_pos.mp (lt_of_lt_of_le (by decide:0<5) (P 0).ge)
  obtain ⟨j,J⟩:=slide G Y W₁ (by rwa [Q]:(q:F)≠0) (by
    rw [Q];exact (div_mul_cancel₀ _ (sub_ne_zero.mpr N.symm)).symm)
  have V₁:plate z f A h o W ∪ plate z f A i j U₀⊆range (3^4):=by
    intro u U
    rcases mem_union.mp U with U|U <;> exact mem_range.mpr (plate_info U).1
  have H:=T 0 (by decide) _ V₁ (by
    intro u U
    refine ⟨by simp,?_⟩
    rcases mem_union.mp U with U|U
    · exact inside C Y U q
    exact sweep G D W₁ J U)
  rw [card_union_of_disjoint (plate_sep _ _ _ _ _ _ _ N),P] at H
  norm_num at H
  omega

theorem six (G:Clan z f A B i l x) (O:Outside z f A)
    (D:Rows54 (Matrix.next z i) U₀ V E₀) (N:h≠i)
    (S:Solid 3 2 ((f ∘ put h) ∘ put o) A)
    (L:j<3^2) (M:e≠o) (C:f (put h (put e j))=B):
    6≤amt (child z h) (f ∘ put h) A o U₀:=by
  obtain ⟨r,R,K,T⟩:=facing G N
  have W:=weak_node G.node h
  obtain ⟨a,b,c,F₁⟩:=Mesh.classify W S M L C
  have Z:=different W T S M L C F₁
  have P:=close G R K S F₁ Z
  have E:=Pure.many S F₁
  rw [←must G O D N P E]
  exact E

theorem dozen (G:Clan z f A B i l x) (O:Outside z f A)
    (D:Rows54 (Matrix.next z i) U₀ V E₀) (N:h≠i):12≤cells z f A h U₀:=by
  obtain ⟨y,Y,C⟩:=Mesh.isolated G N
  obtain ⟨e,u,U,rfl⟩:=breakdown Y
  have G':Clan z f A B i h (put e u):=⟨G.node,G.all,N,put_lt e U,C,G.budget⟩
  have H (o:F) (L:o≠e):6≤amt (child z h) (f ∘ put h) A o U₀:=
    six G O D N (excluded G' (by rw [put_cast];exact L)) U L.symm C
  rw [panel z f A h U₀ e]
  have :=H (e+1) (by simp)
  have :=H (e-1) (by simp)
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Rim
