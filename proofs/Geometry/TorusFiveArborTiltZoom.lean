import TorusFiveArborTiltPowerShape
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy
variable [Fact p.Prime]
local notation "F" => ZMod p

variable {x y:ℤ} {u:ℤ→ℤ}

def zoom (p:ℕ) (f:ι→Point) (x y:ℤ) (i:ι):Point:=
  (((f i).1-x)/p,((f i).2-y)/p)

def lower (p:ℕ) (u:ℤ→ℤ) (y z:ℤ):ℤ:=(u (y+p*z)-u y)/p

omit [Fact p.Prime] in
theorem lower_eq (U:Compatible p (a+1) u) (y z:ℤ):
    (p:ℤ)*lower p u y z=u (y+p*z)-u y:=by
  apply Int.mul_ediv_cancel'
  rw [←Int.modEq_iff_dvd]
  have E:=U 1 (by omega) y (y+p*z)
  rw [pow_one] at E
  exact E (Int.modEq_iff_dvd.mpr (by rw [add_sub_cancel_left];exact dvd_mul_right _ _))

theorem lower_compatible (U:Compatible p (a+1) u) (y:ℤ):
    Compatible p a (lower p u y):=by
  intro t ht b c bc
  have E:=U (t+1) (by omega) (y+p*b) (y+p*c)
  rw [pow_succ'] at E
  apply Int.ModEq.mul_left_cancel' (Int.natCast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero)
  rw [lower_eq U,lower_eq U]
  exact (E (bc.mul_left'.add_left _)).sub_right _

omit [Fact p.Prime] in
theorem height_eq (C:∀i∈V,(f i).2 ≡ y [ZMOD p]) {i:ι} (hi:i∈V):
    (p:ℤ)*(((f i).2-y)/p)=(f i).2-y:=
  Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (C i hi).symm)

theorem zoom_pick (u:ℤ→ℤ):
    pick m u (zoom p f x y) (pick p (fun _=>x) f V)=
      pick (p*m) (fun z=>x+p*u ((z-y)/p)) f V:=by
  ext i
  rw [pick,mem_filter,pick,mem_filter,pick,mem_filter,and_assoc]
  exact and_congr_right fun _=>project_iff

theorem zoom_bound (H:Bound (p*m) k f V) (C:∀i∈V,(f i).2 ≡ y [ZMOD p]) (x:ℤ):
    Bound m k (zoom p f x y) (pick p (fun _=>x) f V):=by
  intro t c
  rw [zoom_pick]
  apply le_trans _ (H t (x-t*y+p*c))
  apply card_le_card
  intro i hi
  rw [pick,mem_filter] at hi ⊢
  refine ⟨hi.1,?_⟩
  have E:t*(f i).2+(x-t*y+p*c)=x+p*(t*(((f i).2-y)/p)+c):=by
    rw [mul_add,mul_left_comm (p:ℤ) t,height_eq C hi.1];ring
  rw [E]
  exact hi.2

theorem zoom_every (U:Compatible p (a+1) u) (C:∀i∈V,(f i).2 ≡ y [ZMOD p]):
    pick (p^a) (lower p u y) (zoom p f (u y) y) (pick p (fun _=>u y) f V)=
      pick (p^(a+1)) u f V:=by
  rw [zoom_pick,pow_succ']
  unfold pick
  apply filter_congr
  intro i hi
  simp [lower_eq U,height_eq C hi]

#print axioms zoom_every

end Energy

end Torus.Projection
