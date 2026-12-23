import TorusFiveArborAnchorPairRoom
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

def label (z:ℕ→ℤ) (i h t:F) := (Place.mk i h t).tone z

def varying (z:ℕ→ℤ) (i h:F) := Active (label z i h)

def repeatedly (z:ℕ→ℤ) (i:F) := ∀h:F,∃k:F,k≠h ∧ varying z i k

structure Both (z:ℕ→ℤ) (i l:F) extends Pair z i l where
  left : repeatedly z i
  right : repeatedly z l

theorem Both.swap (T:Both z i l) : Both z l i := ⟨T.toPair.flip,T.right,T.left⟩

structure Flank (z:ℕ→ℤ) (i l:F) extends Pair z i l where
  left : repeatedly z i
  right : ∃h:F,varying z l h

theorem Both.flank (T:Both z i l) : Flank z i l := by
  obtain ⟨k,_,U⟩:=T.right 0
  exact ⟨T.toPair,T.left,k,U⟩

theorem varying.other (U:varying z i h) (A:F) : ∃ t:F,label z i h t≠A := by
  obtain ⟨t,t',E⟩:=U
  by_contra! L₀
  exact E ((L₀ t).trans (L₀ t').symm)

theorem Pair.localOne (T:Pair z i l) (U:varying z i h) (α:F) :
    Room 3 2 1 ((Place.mk i h α).below z) := by
  obtain ⟨β,E⟩:=U.other (label z i h α)
  have N:β≠α:=by rintro rfl;exact E rfl
  let u:=Place.mk i h α
  let v:=Place.mk i h β
  exact spareAt T.H (u:=u) (v:=v) (j:=2) (s:=β-α) (Or.inr (Or.inr ⟨rfl,rfl,N,rfl,rfl⟩))
    rfl (T.within rfl rfl (by decide) (by decide)) (T.base rfl) (T.base rfl) E

theorem Flank.localTwo (T:Flank z i l) (h α:F) :
    Room 3 2 2 ((Place.mk i h α).below z) := by
  obtain ⟨k,K,U⟩:=T.left h
  obtain ⟨β,E⟩:=U.other (label z i h α)
  exact spareAt T.H (u:=⟨i,h,α⟩) (v:=⟨i,k,β⟩) (j:=1) (s:=k-h)
    (Or.inr (Or.inl ⟨rfl,rfl,K,rfl⟩)) rfl (T.toPair.within rfl rfl (by decide) (by decide))
    (T.toPair.base rfl) (T.toPair.base rfl) E

theorem Flank.localThree (T:Flank z i l) (h α:F) :
    Room 3 2 3 ((Place.mk i h α).below z) := by
  obtain ⟨k,U⟩:=T.right
  obtain ⟨β,E⟩:=U.other (label z i h α)
  exact spareAt T.H (u:=⟨i,h,α⟩) (v:=⟨l,k,β⟩) (j:=0) (s:=l-i)
    (Or.inl ⟨rfl,rfl,T.diff⟩) rfl (T.toPair.between rfl rfl (by decide) (by decide))
    (T.toPair.base rfl) (T.toPair.flip.base rfl) E

theorem Flank.silent (T:Flank z i l) (U:varying z i h) (α:F) :
    Silent 3 2 4 ((Place.mk i h α).below z) := by
  apply spareChain (Place.graph _ T.H)
  intro j J
  rcases (by omega:j=0 ∨ j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl|rfl
  · exact T.toPair.spareZero rfl
  · exact T.toPair.localOne U α
  · exact T.localTwo h α
  exact T.localThree h α

end

end Torus.Pencil.Arbor.Depth.AnchorPair
