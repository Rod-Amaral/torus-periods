import TorusFiveArborBranchRayFrostlineSix
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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

theorem ally (G:Layer 2 4 6 z f) (W:Orchard.Mixed 2 f)
    (Q:NoSix f) (E:matrix f 2 l B=6) (U:busy (matrix f 2) l B)
    (I:l≠h) (Y:B≠A) (K:matrix f 2 h A=5):
    PartialPrefix 3 2 3 (child z l) (f ∘ put l) B:=by
  have P:OpenTips 1 (f ∘ put l):=by
    intro N
    obtain ⟨o,x,_,V⟩:=slice_down N
    let g:=(f ∘ put l) ∘ put o
    have S:Solid 3 1 g (g x):=fun y Y=>V y Y (by simp)
    exact free_tip (A:=B) (f:=f ∘ put l) (by change 5≤matrix f 2 l B;omega)
      (fun j=>Q l B j E) o (g x) (full_size S).ge
  let r:=(A-B)/(h-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr Y.symm) (sub_ne_zero.mpr I.symm)
  have D:A-B=r*(h-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm)).symm
  have H:=G.down W l
  apply P.six H.good H.tint E R
  intro x X C
  have V:=Matrix.anchor_count G.tint (i:=l) (A:=B) X C I.symm D
  have V₁:=load_any G.good.free (d:=2) (put_lt l X) R
  rw [load_step G.good.lip] at V₁
  have V₂:=Peak.blocked G.good G.tint (i:=l) (A:=B) U (neg_ne_zero.mpr R) X C
  unfold matrix at K
  norm_num only [Nat.reduceAdd,Nat.reducePow] at V₁ V₂ ⊢
  omega

theorem Focus.companion (G:Focus z f i h o A) (K:5≤matrix (f ∘ put i) 2 h A)
    (U:11≤matrix f 3 i A) (X:exterior f i A≤9) (Y:B≠A):
    19≤exterior f i B ∧ busy (matrix f 3) i B:=by
  have L (l:F) (I:l≠i) (B:F) (O:B≠A):8≤matrix f 3 l B ∧ matrix f 3 l B≤13:=by
    rcases (show ∀i l:F,l≠i → l=i+1 ∨ l=i-1 by decide) i l I with rfl|rfl
    · simpa only [add_sub_cancel] using And.intro (G.upper K U X (sub_ne_zero.mpr O)).1
        (G.upper K U X (sub_ne_zero.mpr O)).2.1
    simpa only [sub_sub_cancel] using (G.upper K U X (sub_ne_zero.mpr O.symm)).2.2
  have M:=volume f i A (sub_ne_zero.mpr Y)
  simp only [Matrix.rays,←sub_eq_add_neg,sub_neg_eq_add,add_sub_cancel] at M
  have N:A-(B-A)≠A:=by simp [sub_ne_zero.mpr Y]
  have E₁:=L (i+1) (by simp) _ N
  have E₂:=L (i-1) (by simp) _ N
  refine ⟨by unfold exterior;omega,?_⟩
  have H (r:F) (R:r≠0):0<Matrix.rays (matrix f 3) i B r:=by
    unfold Matrix.rays
    by_cases V:B+r=A
    · have O:B-r≠A:=by
        rw [←V]
        exact ((show ∀B r:F,r≠0 → B+r≠B-r by decide) _ _ R).symm
      have :=L (i-1) (by simp) _ O
      omega
    have :=L (i+1) (by simp) _ V
    omega
  exact ⟨H _ one_ne_zero,H _ (by decide)⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
