import TorusFiveSmall

/-! Working modulo 25 with two input digits at a time. -/
namespace Torus.Five.Profile
open Torus.Pencil Balanced Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Grid := ℤ → ℤ → Prop

structure Safe (M : Grid) : Prop where
  congr : ∀ {x y u v : ℤ}, M x y → x ≡ u [ZMOD 25] → y ≡ v [ZMOD 25] → M u v
  line : ∀ {x y z p q r s t : ℤ}, M x p → M y q → M z r →
    (x:K) ≠ y → (x:K) ≠ z → (y:K) ≠ z → (s:K) ≠ 0 →
    p ≡ s*x+t [ZMOD 25] → q ≡ s*y+t [ZMOD 25] → r ≡ s*z+t [ZMOD 25] → False

def move (M : Grid) (u v b : ℤ) : Grid := fun x y => M (u+x) (v+b*y)

namespace Safe
variable {M : Grid} {x y z p q r s t u v b : ℤ}

theorem shift (h : Safe M) (u v : ℤ) (bn : (b:K) ≠ 0) : Safe (move M u v b) := by
  constructor
  · intro x y w z m a c
    exact h.congr m (a.add_left u) ((c.mul_left b).add_left v)
  intro x y z p q r s t mx my mz xy xz yz sn a c d
  have line {x y : ℤ} (e : y ≡ s*x+t [ZMOD 25]) :
      v+b*y ≡ (b*s)*(u+x)+(v+b*t-b*s*u) [ZMOD 25] := by
    rw [show (b*s)*(u+x)+(v+b*t-b*s*u)=v+b*(s*x+t) by ring]
    exact (e.mul_left b).add_left v
  exact h.line mx my mz (by simpa using xy) (by simpa using xz) (by simpa using yz)
    (by rw [Int.cast_mul];exact mul_ne_zero bn sn) (line a) (line c) (line d)

theorem det (h : Safe M) (mx : M x p) (my : M y q) (mz : M z r)
    (xy : (x:K) ≠ y) (xz : (x:K) ≠ z) (yz : (y:K) ≠ z) (vn : ((q-p:ℤ):K) ≠ 0)
    (col : (25:ℤ) ∣ (y-x)*(r-p)-(z-x)*(q-p)) : False := by
  obtain ⟨t,nt,a,c⟩ := ratio_two (u:=y-x) (b:=1)
    (by rw [Int.cast_sub];exact sub_ne_zero.mpr xy.symm) vn (by decide) col
  rw [one_mul] at a c
  apply h.line mx my mz xy xz yz (s:=t.val) (t:=p-t.val*x)
  · rw [Int.cast_natCast]
    exact fun e => nt ((ZMod.natCast_eq_zero_iff _ _).mp e)
  · rw [show (t.val:ℤ)*x+(p-t.val*x)=p by ring]
  · rw [show (t.val:ℤ)*y+(p-t.val*x)=t.val*(y-x)+p by ring]
    simpa using a.add_right p
  rw [show (t.val:ℤ)*z+(p-t.val*x)=t.val*(z-x)+p by ring]
  simpa using c.add_right p

theorem projected (h : Safe M) {i j k p q r x y z s c : ℤ}
    (sn : (s:K) ≠ 0) (ij : (i:K) ≠ j) (ik : (i:K) ≠ k) (jk : (j:K) ≠ k)
    (I : M (i+5*p) (c+s*i+5*x)) (J : M (j+5*q) (c+s*j+5*y))
    (W : M (k+5*r) (c+s*k+5*z)) :
    ((j:K)-k)*(x-s*p) + ((k:K)-i)*(y-s*q) + ((i:K)-j)*(z-s*r) ≠ 0 := by
  intro e
  have five : (5:K) = 0 := by decide
  obtain ⟨m,hm⟩ := five_dvd ((j-k)*(x-s*p)+(k-i)*(y-s*q)+(i-j)*(z-s*r)) (by push_cast;exact e)
  apply h.det I J W (by simpa [five] using ij) (by simpa [five] using ik) (by simpa [five] using jk)
  · simpa [five] using sub_ne_zero.mpr ((mul_right_injective₀ sn).ne ij.symm)
  refine ⟨(q-p)*(z-x) - (r-p)*(y-x) - m,?_⟩
  linear_combination -5*hm

#print axioms projected
end Safe
end Torus.Five.Profile
