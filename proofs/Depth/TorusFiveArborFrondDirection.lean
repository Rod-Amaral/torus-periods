import TorusFiveArborFrondRigid
import TorusFiveArborBarrierRate
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Frond
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}

open Torus.Pencil.Arbor.Depth.Fringe
local notation "Trial" => Torus.Pencil.Arbor.Depth.Fringe.Stage

def Gentle (m d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀x<3^(m+1),f x=A → ∀r:F,r≠0 → 6*load (m+1) d r z x≤3^m

theorem Gentle.down (Q:Gentle (m+1) d z f A) (L:Lip 3 z) (i:F):
    Gentle m d (child z i) (f ∘ put i) A:=by
  intro x X C r R
  have K:=Q _ (put_lt i X) C r R
  rw [load_step L,pow_succ'] at K
  omega

def strip (a:ℕ) (f:ℕ→F) (A i:F):Finset ℕ:=
  (range (3^a)).filter (fun u=>f (put i u)=A)

def paint (d:ℕ) (z:ℕ→ℤ) (i:F) (x:ℕ):F:=tint 3 d z (put i x)

theorem charge (L:Lip 3 z) (P:PartialPrefix 3 (a+1) d z f A)
    (Q:Gentle a d z f A):Cheap (strip a f A) (paint d z) (3^a):=by
  intro i B X r R
  obtain ⟨x,Y⟩:=card_pos.mp X
  obtain ⟨V,Z⟩:=mem_filter.mp Y
  obtain ⟨U,C⟩:=mem_filter.mp V
  have H:=Q _ (put_lt i (mem_range.mp U)) C r R
  rw [load_step L] at H
  apply le_trans _ H
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.le_add_right _ _)
  unfold price cross
  rw [←sum_erase_add _ _ (mem_univ i)]
  apply le_trans _ (Nat.le_add_right _ _)
  apply sum_le_sum
  intro l J
  rw [sum_boole,Nat.cast_id]
  apply card_le_card
  intro y K
  obtain ⟨W,M⟩:=mem_filter.mp K
  obtain ⟨T,E⟩:=mem_filter.mp W
  refine mem_filter.mpr ⟨T,(mem_erase.mp J).1,?_⟩
  apply tint_match (U:=(put l y:ℤ)-put i x)
  · rw [Nat.zero_add]
    exact P _ (put_lt i (mem_range.mp U)) C _ (put_lt l (mem_range.mp T)) E
  · simp
  simp only [Nat.zero_add,Int.cast_sub,Int.cast_natCast,put_cast]
  unfold paint at M Z
  linear_combination M-Z

end Torus.Pencil.Arbor.Depth.Frond
