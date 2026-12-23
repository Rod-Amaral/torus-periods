import TorusFiveArborBranchRayFrostCarry
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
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


theorem amount.total (α β:F):amount 2 1 α β 0+amount 2 1 α β 1+amount 2 1 α β 2=3:=
  (show ∀α β:F,amount 2 1 α β 0+amount 2 1 α β 1+amount 2 1 α β 2=3 by decide) α β

theorem Blocks.paid (G:Blocks 1 d z f A κ) (H:Lip 3 z) (P:PartialPrefix 3 2 d z f A)
    (I:i≠l) (J:i≠h) (K:l≠h)
    (V:matrix f 1 l A=2) (W:matrix f 1 h A=1)
    (X:x<3^1) (C:f (put i x)=A)
    (L:1≤need 1 b d (child z i) x) (Q:need 2 b d z (put i x)≤6)
    (r:F) (R:r≠0):
    Flow.toll 3 2 z (put i x) d r =
      amount 2 1 (slopeAt κ i l) (slopeAt κ i h) r+3*Flow.toll 3 1 (child z i) x d r:=by
  have P₁:=G.bill H P I J K X C 1
  have P₂:=G.bill H P I J K X C 2
  have E:=amount.total (slopeAt κ i l) (slopeAt κ i h)
  simp only [V,W,Nat.reduceAdd] at P₁ P₂
  cases b with
  | zero=>
    have P₀:=G.bill H P I J K X C 0
    simp only [V,W,Nat.reduceAdd] at P₀
    rw [zero_price,Orchard.total] at L Q
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>omega
  | succ b=>
    have P₀:=G.tail H P I J K X C b
    simp only [V,W,Nat.reduceAdd] at P₀
    rw [flow_parts] at L Q
    rcases (show ∀r:F,r≠0 → r=1 ∨ r=2 by decide) r R with rfl|rfl <;>omega

theorem split_amount {α β γ:F}
    (E:amount 2 1 α β r+3*a=amount 2 1 α γ r+3*b):
    β=r ↔ γ=r:=by
  unfold amount at E
  rw [add_assoc,add_assoc,Nat.add_left_cancel_iff] at E
  have K:(if β=r then 1 else 0)=(if γ=r then 1 else 0):=by
    have V:=(congrArg (fun x:ℕ=>x%3) E)
    change (_+3*a)%3=(_+3*b)%3 at V
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at V
    split_ifs at V ⊢ <;>exact V
  split_ifs at K <;>simp_all

theorem Blocks.matching (G:Blocks 1 d z f A κ) (H:Lip 3 z) (P:PartialPrefix 3 2 d z f A)
    (I:i≠l) (J:i≠h) (K:l≠h)
    (U:matrix f 1 i A=2) (V:matrix f 1 l A=2) (W:matrix f 1 h A=1)
    (M:∀i:F,PartialPrefix 3 1 d (child z i) (f ∘ put i) A)
    (Q:∀w<3^2,f w=A→need 2 b d z w≤6):
    slopeAt κ i h = slopeAt κ l h:=by
  obtain ⟨x,X,C,L⟩:=Summit.pair_fee (Lip.sub H i) (M i) U b
  obtain ⟨y,Y,D,L'⟩:=Summit.pair_fee (Lip.sub H l) (M l) V b
  have T (r:F) (R:r≠0):slopeAt κ i h=r ↔ slopeAt κ l h=r:=by
    have E₁:=G.paid H P I J K V W X C L (Q _ (put_lt i X) C) r R
    have E₂:=G.paid H P I.symm K J U W Y D L' (Q _ (put_lt l Y) D) r R
    have K₁:=stable_toll (put_lt i X) (P _ (put_lt l Y) D _ (put_lt i X) C) r
    have K₂:=stable_toll (put_lt l Y) (P _ (put_lt i X) C _ (put_lt l Y) D) r
    rw [slopeAt.swap κ l i] at E₂
    exact split_amount (α:=slopeAt κ i l) (a:=Flow.toll 3 1 (child z i) x d r)
      (b:=Flow.toll 3 1 (child z l) y d r) (E₁.symm.trans ((le_antisymm K₁ K₂).trans E₂))
  by_cases R:slopeAt κ l h=0
  · rw [R];by_contra L₁;exact L₁ (R.symm.trans ((T _ L₁).mp rfl) |>.symm)
  exact (T _ R).mpr rfl

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
