import TorusFiveArborFrondDirection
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

theorem align (L:Lip 3 z) (P:PartialPrefix 3 (a+1) d z f A)
    (Q:Gentle a d z f A) (Y:3^a<groupSize 3 (a+1) f A)
    (M:3^a<3*groupSize 3 a (f ∘ put i) A) (N:3*groupSize 3 a (f ∘ put i) A≤2*3^a):
    PartialPrefix 3 a d (child z i) (f ∘ put i) A:=by
  have K:=charge L P Q
  rw [Density.count] at Y
  have T:3^a<∑l:F,#(strip a f A l):=Y
  obtain ⟨B,X⟩:=K.fat (i:=i) M T
  have R:=K.big X N T
  have W (u:ℕ) (U:u<3^a) (C:f (put i u)=A):paint d z i u=B:=by
    apply R
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr U,C⟩,rfl⟩⟩
  intro x U C y V E
  have Z:=equal_tint (P _ (put_lt i U) C _ (put_lt i V) E)
    ((W y V E).trans (W x U C).symm)
  rw [dy L,pow_succ'] at Z
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp Z

end Torus.Pencil.Arbor.Depth.Frond
