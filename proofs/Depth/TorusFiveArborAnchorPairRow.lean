import TorusFiveArborAnchorPairThird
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

variable {u v w : Place}

def strip (W:Place→ℕ) (i h:F) := ∑ t:F,W ⟨i,h,t⟩
def rowCost (W:Place→ℕ) (i:F) := ∑h:F,strip W i h

theorem pairSum (f:F→ℕ) (J:i≠l) : f i+f l≤∑x:F,f x := by
  have E:=sum_le_sum_of_subset (f:=f) (subset_univ ({i,l}:Finset F))
  rw [sum_pair J] at E
  exact E

theorem tripleSum (f:F→ℕ) (I:i≠l) (J:i≠h) (K:l≠h) :
    f i+f l+f h≤∑x:F,f x := by
  have E:=sum_le_sum_of_subset (f:=f) (subset_univ ({i,l,h}:Finset F))
  rw [sum_insert (by simp [I,J]),sum_pair K,←add_assoc] at E
  exact E

theorem rowCount (T:Both z i l) (P:¬seen z l A) (W:Place→ℕ)
    (Q:∀h t:F,label z i h t=A → 27≤W ⟨i,h,t⟩) :
    189 ≤ rowCost W i := by
  obtain ⟨h,c,k,N,D₀,E,U,V₀,K⟩:=T.split P
  have B₀ (s:F) (L₀:varying z i s) : 54 ≤ strip W i s := by
    obtain ⟨α,β,I,J,R₀⟩:=T.repeats L₀ P
    exact (Nat.add_le_add (Q _ _ J) (Q _ _ R₀)).trans (pairSum (fun t=>W ⟨i,s,t⟩) I)
  have B₁:81≤strip W i k:=by
    have H:=sum_le_sum (s:=univ) (fun t _=>Q _ _ (K t))
    simpa [strip,ZMod.card] using H
  exact (Nat.add_le_add (Nat.add_le_add (B₀ h U) (B₀ c V₀)) B₁).trans
    (tripleSum (strip W i) N D₀ E)

theorem rowAt (W:Place→ℕ) (v:Place) : W v ≤ rowCost W v.row := by
  apply le_trans _ (single_le_sum (f:=strip W v.row) (fun _ _=>Nat.zero_le _) (mem_univ v.part))
  exact single_le_sum (f:=fun a=>W ⟨v.row,v.part,a⟩) (fun _ _=>Nat.zero_le _) (mem_univ v.tile)

end

end Torus.Pencil.Arbor.Depth.AnchorPair
