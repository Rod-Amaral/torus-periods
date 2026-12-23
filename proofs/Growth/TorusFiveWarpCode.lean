import TorusFiveWarpJump
namespace Torus.Refine.Warp
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}

variable {g:ℕ→ℕ}

structure Split (m b r k:ℕ) (g:ℕ→ℕ) : Prop where
  bound : ∀x,g x≤k
  same : ∀{x y},index m b r x=index m b r y→g x=g y
  rigid : ∀{x y z}, x≠y → x≠z → y≠z → Near m b 1 x y → Near m b 1 x z →
    area x y z (g x) (g y) (g z)=0 → index m b r x=index m b r y ∧
      index m b r x=index m b r z

def tag (m b r x:ℕ):= index m b (r*2) x % 2

def addBit (m b r k:ℕ) (g:ℕ→ℕ) (x:ℕ):=
  tag m b r x*((r*2+1)*k)+g x

theorem half_index (m b x:ℕ) (hr:0<r) :
    index m b (r*2) x / 2=index m b r x:=by
  have B:=band_sum (x:=x) (m:=m) (b:=b) hr
  have D:=band_sum (x:=x) (m:=m) (b:=b) (show 0<r*2 by omega)
  rw [←mul_assoc b r,show r*2*band m b x=2*(r*band m b x) by ring] at D
  have h:=band_back (m:=m) (b:=b*r) (x:=x) (by decide:0<2)
  omega

theorem apart (s:Split m b r k g) (e:tag m b r x≠tag m b r y) :
    ((r*2:ℕ):ℤ)*k≤|(addBit m b r k g y:ℤ)-addBit m b r k g x|:=by
  have a:=s.bound x
  have v:=s.bound y
  have t:tag m b r x<2:=Nat.mod_lt _ (by decide)
  have w:tag m b r y<2:=Nat.mod_lt _ (by decide)
  rcases (by omega:tag m b r x=0 ∧ tag m b r y=1 ∨ tag m b r x=1 ∧ tag m b r y=0) with h|h
  · rw [addBit,addBit,h.1,h.2,one_mul,zero_mul,zero_add]
    push_cast
    apply le_trans _ (le_abs_self _)
    linarith
  rw [abs_sub_comm,addBit,addBit,h.1,h.2,one_mul,zero_mul,zero_add]
  push_cast
  apply le_trans _ (le_abs_self _)
  linarith

theorem tight (s:Split m b r k g) (e:tag m b r x=tag m b r y) :
    |(addBit m b r k g y:ℤ)-addBit m b r k g x|≤k:=by
  have:=s.bound x
  have:=s.bound y
  rw [addBit,addBit,e]
  exact abs_le.mpr (by omega)

#print axioms apart
end Torus.Refine.Warp
