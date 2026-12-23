import TorusFiveArborBranchRayFenSquare
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fen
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth

theorem active (G:Plane k 2 n z f)
    (V:groupSize 3 3 f A=18):
    ∃i:F,Visible 3 2 f i A ∧ PartialPrefix 3 2 3 (child z i) (f ∘ put i) A:=by
  obtain ⟨i,l,h,B,I,J,K,Y,P,W⟩:=G.tips.matched V
  let r:=(B-A)/(l-i)
  have E:B-A=r*(l-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr Y) (sub_ne_zero.mpr I.symm)
  have Z:9<3*(matrix f 2 l B-1)+Matrix.rays (matrix f 2) l B r:=by
    rw [rays_ext _ I.symm K J,show B+r*(i-l)=A by linear_combination E,
      show B+r*(h-l)=A-(B-A) by
        rw [(show ∀i l h:F,i≠l → i≠h → l≠h → h-l=l-i by decide) _ _ _ I J K,←E]
        exact (show ∀A B:F,B+(B-A)=A-(B-A) by decide) _ _]
    have V₁:matrix f 2 i A=6:=G.tips.level V i
    have V₂:matrix f 2 h A=6:=G.tips.level V h
    have U:=Peak.three_labels (f ∘ put h) 2 A (sub_ne_zero.mpr Y)
    rw [add_sub_cancel] at U
    norm_num only [Nat.reducePow] at U
    unfold matrix at *
    omega
  have K₁:=G.good.high_odd (by decide)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have H:=G.beam (d:=2) (by decide)
  have X₀:Visible 3 2 f i A:=by
    apply Visible.of_common Y.symm
    intro o V₀
    have V₁:o=l ∨ o=h:=(show ∀i l h o:F,i≠l → i≠h → l≠h → o≠i → o=l ∨ o=h by decide) i l h o I J K V₀
    have V₂:0<matrix f 2 o B:=by rcases V₁ with rfl|rfl <;> omega
    unfold matrix at V₂
    obtain ⟨u,U⟩:=card_pos.mp V₂
    exact ⟨u,mem_range.mp (mem_filter.mp U).1,(mem_filter.mp U).2⟩
  refine ⟨i,X₀,(G.down i).six (G.tips.level V i) R ?_⟩
  intro x X C
  have N:=slot H G.low X C I R E (G.tips.spots V l Y) Z (by omega)
  have M:=H.limit G.low (i:=i) (neg_ne_zero.mpr R) X C
  rw [rays_ext _ J I K.symm,
    show A+-r*(h-i)=B by
      rw [(show ∀i l h:F,i≠l → i≠h → l≠h → h-i=-(l-i) by decide) _ _ _ I J K,neg_mul_neg,←E]
      ring] at M
  norm_num only [Nat.reducePow] at M
  omega

theorem choose (Q:OpenTips 3 f) (V:groupSize 3 4 f A=54):
    ∃i:F,Visible 3 3 f i A:=by
  let m:=fun i:F=>matrix f 3 i (A+1)
  have D:∃i:F,(5≤m (i+1) ∧ 5≤m (i-1)) ∨ (m (i+1)≤4 ∧ m (i-1)≤4):=by
    by_contra! R
    have X:=R 0
    have Y:=R 1
    have Z:=R 2
    rw [zero_add,show (0:F)-1=2 by decide] at X
    rw [show (1:F)+1=2 by decide,sub_self] at Y
    rw [show (2:F)+1=0 by decide,show (2:F)-1=1 by decide] at Z
    omega
  obtain ⟨i,P⟩:=D
  have E:∃B:F,B≠A ∧ 5≤matrix f 3 (i+1) B ∧ 5≤matrix f 3 (i-1) B:=by
    rcases P with P|P
    · exact ⟨A+1,by simp,P⟩
    have L (l:F) (U:m l≤4):5≤matrix f 3 l (A-1):=by
      have K:=Peak.three_labels (f ∘ put l) 3 A one_ne_zero
      have J:matrix f 3 l A=18:=Q.level V l
      unfold m at U
      unfold matrix at U J ⊢
      norm_num only [Nat.reducePow] at K
      omega
    exact ⟨A-1,by simp,L _ P.1,L _ P.2⟩
  obtain ⟨B,Y,J,K⟩:=E
  refine ⟨i,Visible.of_common Y.symm ?_⟩
  intro o P₁
  have P₂:o=i+1 ∨ o=i-1:=(show ∀i o:F,o≠i → o=i+1 ∨ o=i-1 by decide) i o P₁
  have P₃:0<matrix f 3 o B:=by rcases P₂ with rfl|rfl <;> omega
  unfold matrix at P₃
  obtain ⟨u,U⟩:=card_pos.mp P₃
  exact ⟨u,mem_range.mp (mem_filter.mp U).1,(mem_filter.mp U).2⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Fen
