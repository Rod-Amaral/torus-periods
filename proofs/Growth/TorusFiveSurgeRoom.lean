import TorusFiveSurgeBand
namespace Torus.Distribution.Surge
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z:ℕ} {S T:Finset ℕ}

theorem square (n:ℕ) (nz:4≤n) : n^2≤2^n:=by
  induction n,nz using Nat.le_induction with
  | base=>decide
  | succ k h ih=>
    rw [pow_succ (2:ℕ) k]
    nlinarith only [ih,h,Nat.mul_le_mul_right k h]

theorem far_room (s2:2≤s) (tbig:64*(s+3)^2≤t) (rr:2^t≤r) :
    (2^25)^s*t^(s+3)≤r*1^(s+2):=by
  let d:=2*(s+3)
  let a:=t/d
  have min:2*d≤a:=(Nat.le_div_iff_mul_le (by unfold d;omega:0<d)).mpr (by
    unfold d
    nlinarith only [tbig,Nat.zero_le ((s+3)^2)])
  have h:t<a*d+d:=Nat.lt_div_mul_add (a:=t) (by unfold d;omega:0<d)
  have e:d*a≤t:=Nat.mul_div_le _ _
  have ge:4≤a:=by unfold d at min;omega
  have bound:t≤a^2:=by nlinarith only [min,ge,h,Nat.mul_le_mul_left a min]
  have hi:25*s+a*(s+3)≤t:=by unfold d at e;nlinarith only [e,tbig,s2,Nat.zero_le (s^2)]
  rw [one_pow,mul_one]
  calc
    _ ≤ (2^25)^s*(2^a)^(s+3):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bound.trans (square _ ge)) _)
    _ = 2^(25*s+a*(s+3)):=by rw [←pow_mul,←pow_mul,←pow_add]
    _ ≤ _:=(Nat.pow_le_pow_right (by decide) hi).trans rr

theorem near_room (s2:2≤s) (ratio:2^(30*s)*t≤r) :
    (2^25)^s*t^(s+3)≤r*(t/4+1)^(s+2):=by
  have compare: (2^25)^s*4^(s+2) ≤ 2^(30*s):=by
    rw [show 4=2^2 by decide,←pow_mul,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ = (2^25)^s*t*t^(s+2):=by rw [pow_succ' t (s+2),mul_assoc]
    _ ≤ (2^25)^s*t*(4*(t/4+1))^(s+2):=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (2^25)^s*4^(s+2)*t*(t/4+1)^(s+2):=by rw [mul_pow];ring
    _ ≤ _:=Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ compare).trans ratio)

end Torus.Distribution.Surge
