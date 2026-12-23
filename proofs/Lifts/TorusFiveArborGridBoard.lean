import TorusFiveArborLastUniversal
import TorusFiveArborWordExact
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

structure Board (m:ℕ) (z:ℕ→ℤ):Prop where
  good:Feasible 3 (m+2) (m+2+(m+1)+1) z
  flat:Prefix 3 (m+2) (m+1) z

def color (m:ℕ) (z:ℕ→ℤ):ℕ→ZMod 3:=tint 3 (m+1) z

def tilt (Y:ℕ→ZMod 3) (r:ZMod 3) (u:ℕ):ZMod 3:=Y u-r*u

def privateAt (m:ℕ) (Y:ℕ→ZMod 3) (i:ZMod 3):Prop:=
  ∃a:ZMod 3,(∃x<3^(m+1),Y (put i x)=a) ∧
    ∀j:ZMod 3,j≠i → ∀x<3^(m+1),Y (put j x)≠a

def varied (m:ℕ) (Y:ℕ→ZMod 3) (i:ZMod 3):Prop:=
  ∃u<3^m,∃α β:ZMod 3,Y (put i (slot 3 m u α))≠Y (put i (slot 3 m u β))

theorem Board.move (H:Board m z) (r:ZMod 3):
    Board m (translate 3 (m+1) r z):=by
  refine ⟨Torus.Chain.shear H.good r,?_⟩
  intro x X y U
  exact ((asTogether H.flat).shift r) _ (mem_range.mpr X) _ (mem_range.mpr U)

theorem color_move (m:ℕ) (z:ℕ→ℤ) (r:ZMod 3):
    color m (translate 3 (m+1) r z)=tilt (color m z) r:=by
  funext x
  simp only [color,tint,translate,tilt]
  rw [mul_assoc,sub_eq_add_neg,←mul_neg,Int.add_mul_ediv_left _ _ (by simp)]
  simp [sub_eq_add_neg]

theorem varied_move (m:ℕ) (Y:ℕ→ZMod 3) (r i:ZMod 3):
    varied m (tilt Y r) i ↔ varied m Y i:=by
  simp only [varied,tilt,put_cast,ne_eq,sub_left_inj]

theorem Board.special (H:Board m z) (X:x<3^m)
    (Q:Good 3 (m+1) (m+1) z (put I x)):privateAt m (color m z) I:=by
  obtain ⟨α,β,N,T⟩:=Q
  rw [slot_put,slot_put] at T
  have B:Full 3 (m+1) (m+1) z 0 (put I (slot 3 m x α)) (put I (slot 3 m x β)):=by
    constructor
    · rw [←slot_put,←slot_put]
      exact slot_exact N
    simpa [matchAt,Int.modEq_zero_iff_dvd,show m+1+1+(m+1)=m+1+(m+1+1) by omega] using T
  refine ⟨_,⟨_,slot_lt X α,rfl⟩,?_⟩
  intro j J u U G
  have E:put j u≠put I (slot 3 m x β):=by
    intro W
    exact J (by simpa only [put_cast] using congrArg (fun a:ℕ=>(a:ZMod 3)) W)
  apply B.alone H.good (put_lt I (slot_lt X _)) (put_lt I (slot_lt X _))
    (put_lt j U) E (.inr (by omega))
  apply (Shift.put_diff I j (slot 3 m x α) u).meets (sub_ne_zero.mpr J) (by omega)
  · rw [zero_add]
    exact H.flat _ (put_lt I (slot_lt X _)) _ (put_lt j U)
  rw [zero_add,zero_mul,add_zero]
  exact G

end Grid

end Three

end Last

end Torus.Chain.Canopy
