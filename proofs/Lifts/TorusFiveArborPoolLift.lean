import TorusFiveArborPoolSection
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

def high (p k:ℕ) (z:ℕ→ℤ) (U:ℤ) (v:ℕ):Point:=(v,U+(p:ℤ)^k*(p*z v))

omit [Fact p.Prime] in
theorem low (p k:ℕ) (z:ℕ→ℤ) (U:ℤ) (v:ℕ):
    (high p k z U v).2≡U [ZMOD (p:ℤ)^k]:=by simp [high]

theorem same (P:Feasible p k h z)
    (X:x₀<p^k) (Y:y₀<p^k) (Z:z₀<p^k) (A:x₀≠y₀) (B:x₀≠z₀) (C:y₀≠z₀):
    ¬Line (p^k) (p^(k+h)) (high p k z U x₀) (high p k z U y₀) (high p k z U z₀):=by
  intro T
  have K:=exactFlat T
  rw [Nat.cast_pow,Nat.cast_pow,pow_add,←one_mul ((p:ℤ)^k)] at K
  apply P.free _ X _ Y _ Z A B C
  apply Digits.Flat.line
  rw [Nat.cast_pow,Nat.cast_pow]
  apply shrink (one_ne_zero: (1:ℤ)≠0)
    (pow_ne_zero k (Int.natCast_ne_zero.mpr (prime p).ne_zero))
  · simpa only [one_mul] using K
  all_goals simp [high,Tree.pt,mul_sub]

theorem pair (P:Lip p z) (K:k≤h) (N:¬U≡V [ZMOD (p:ℤ)^k])
    (X:x₀<p^k) (Y:y₀<p^k) (D:x₀≠y₀):
    ¬Line (p^k) (p^(k+h)) (high p k z U x₀) (high p k z U y₀) (high p k z V z₀):=by
  intro T
  obtain ⟨x₁,y₁,z₁,w₁,A,B,C,G,H⟩:=exactFlat T
  rw [Nat.cast_pow] at A
  rw [Nat.cast_pow] at B G
  have F:¬(p:ℤ)^k∣x₁:=fun Q=>D ((mod_nat.mp (A.dvd_iff.mp Q)).eq_of_lt_of_lt X Y)
  have J:¬(p:ℤ)^k∣w₁:=by
    intro Q
    have M:=(G.of_dvd (pow_dvd_pow _ (Nat.le_add_right k h))).trans
      ((low _ _ _ _ _).sub (low _ _ _ _ _))
    exact N (Int.modEq_iff_dvd.mpr (M.dvd_iff.mp Q))
  obtain ⟨e,R,E⟩:=order_below F
  obtain ⟨t,W,L⟩:=order_below J
  have I:(p:ℤ)^e∣z y₀-z x₀:=P ((A.of_dvd (pow_dvd_pow _ R.le)).dvd_iff.mp E.1)
  have Y₁:(p:ℤ)^(k+e)∣y₁:=by
    apply (B.of_dvd (pow_dvd_pow _ (by omega:k+e≤k+h))).dvd_iff.mpr
    simp only [high,add_sub_add_left_eq_sub,←mul_sub,pow_add]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right I _)
  apply E.2
  apply remove L
  rw [H]
  exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (show e+1+t≤k+e by omega)).trans Y₁) _

#print axioms same
#print axioms pair

end Lift

end SectionLine

end Torus.Compression
