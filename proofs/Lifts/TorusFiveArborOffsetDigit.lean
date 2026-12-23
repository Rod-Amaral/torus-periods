import TorusFiveArborOffsetCap
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

def remDigit (p a:ℕ) (X Y:ℤ):ZMod p:=↑((X-Y)/(p:ℤ)^a)

def tag (p a:ℕ) (F G:ι→ℤ) (t c:ℤ) (i:ι):ZMod p:=remDigit p a (G i) (t*F i+c)

theorem raise (P:X≡Y [ZMOD (p:ℤ)^a]) (T:remDigit p a X Y=↑U):
    X≡Y+(p:ℤ)^a*U [ZMOD (p:ℤ)^(a+1)]:=by
  rw [remDigit,ZMod.intCast_eq_intCast_iff] at T
  have B:=T.mul_left' (c:=(p:ℤ)^a)
  rw [Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp P.symm)] at B
  rw [pow_succ,add_comm]
  simpa only [sub_add_cancel] using B.add_right Y

theorem raise_low (H:0<h)
    (P:On p a F₀ G i t₀ c₀)
    (T:tag p a F₀ G t₀ c₀ i=μ*(F₀ i:ZMod p)) (ν:ZMod p):
    On p (a+1) F₀ G i (t₀+(p:ℤ)^a*μ.val) (c₀+(p:ℤ)^(a+h)*ν.val):=by
  have Q:remDigit p a (G i) (t₀*F₀ i+c₀)=↑((μ.val:ℤ)*F₀ i):=by
    simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact T
  apply (raise P Q).trans
  rw [Int.modEq_iff_dvd,show
    (t₀+(p:ℤ)^a*μ.val)*F₀ i+(c₀+(p:ℤ)^(a+h)*ν.val)-
      (t₀*F₀ i+c₀+(p:ℤ)^a*(μ.val*F₀ i))=(p:ℤ)^(a+h)*ν.val by ring]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem raise_high (P:On p (a+h) F₀ G i t₀ c₀) (L:(p:ℤ)^h∣F₀ i)
    (T:tag p (a+h) F₀ G t₀ c₀ i=μ*remDigit p h (F₀ i) 0+ν):
    On p (a+1+h) F₀ G i (t₀+(p:ℤ)^a*μ.val) (c₀+(p:ℤ)^(a+h)*ν.val):=by
  let e:=F₀ i/(p:ℤ)^h
  have Q:remDigit p (a+h) (G i) (t₀*F₀ i+c₀)=↑((μ.val:ℤ)*e+ν.val):=by
    simpa [e,tag,remDigit] using T
  have M:=(raise P Q)
  rw [show a+h+1=a+1+h by omega] at M
  apply M.trans
  have K:(p:ℤ)^h*e=F₀ i:=Int.mul_ediv_cancel' L
  rw [pow_add _ a h]
  suffices R:t₀*F₀ i+c₀+(p:ℤ)^a*p^h*((μ.val:ℤ)*e+ν.val)=
      (t₀+(p:ℤ)^a*μ.val)*F₀ i+(c₀+(p:ℤ)^a*p^h*ν.val) by rw [R]
  linear_combination (p:ℤ)^a*μ.val*K

#print axioms raise_high

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
