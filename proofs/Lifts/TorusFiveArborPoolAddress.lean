import TorusFiveArborPoolReal
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace SectionLine
variable {F:ι→Point} {x y u v:ℤ}

namespace Lift
open Torus.Chain Torus.Compression.Pivot Torus.Compression.Pivot.Majority.Rays.Fan
variable {F₀ G:ι→ℤ} {I:Finset ι} {U₀ V₀ W₀:ℤ} {x₀ y₀ z₀:ℕ}

def shift (p:ℕ) (z:ℕ→ℤ) (x:ℕ):ℤ:=x+p*z x

omit [Fact p.Prime] in
theorem shift_back (P:Lip p z) (N:shift p z x₀≡shift p z y₀ [ZMOD (p:ℤ)^k]):
    (x₀:ℤ)≡y₀ [ZMOD (p:ℤ)^k]:=by
  induction k with
  | zero=>simp [Int.modEq_iff_dvd]
  | succ k ih=>
    have H:=Int.modEq_iff_dvd.mp (ih (N.of_dvd (pow_dvd_pow _ (Nat.le_succ k))))
    have S:(p:ℤ)*z x₀≡p*z y₀ [ZMOD (p:ℤ)^(k+1)]:=by
      rw [Int.modEq_iff_dvd,←mul_sub,pow_succ']
      exact mul_dvd_mul_left _ (P H)
    simpa only [shift,add_sub_cancel_right] using N.sub S

def address (p a:ℕ) (z:ℕ→ℤ) (u v:ℕ):ℤ:=u+(p:ℤ)^a*shift p z v

omit [Fact p.Prime] in
theorem first (X:x₀<p^a) (Y:y₀<p^a) (u v:ℕ)
    (Q:address p a z x₀ u≡address p a z y₀ v [ZMOD (p:ℤ)^(a+k)]):x₀=y₀:=by
  have B:=(Q.of_dvd (pow_dvd_pow _ (Nat.le_add_right a k)))
  have V (t w:ℕ):address p a z t w≡t [ZMOD (p:ℤ)^a]:=by simp [address]
  have L:=(V x₀ u).symm.trans (B.trans (V y₀ v))
  rw [←Int.natCast_pow,Int.natCast_modEq_iff] at L
  exact L.eq_of_lt_of_lt X Y

theorem last (P:Lip p z) {u v:ℕ}
    (Q:address p a z x₀ u≡address p a z x₀ v [ZMOD (p:ℤ)^(a+k)]):
    (u:ℤ)≡v [ZMOD (p:ℤ)^k]:=by
  rw [address,address,Int.modEq_iff_dvd,add_sub_add_left_eq_sub,←mul_sub,pow_add,
    Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
    ←Int.modEq_iff_dvd] at Q
  exact shift_back P Q

#print axioms shift_back
#print axioms last

end Lift

end SectionLine

end Torus.Compression
