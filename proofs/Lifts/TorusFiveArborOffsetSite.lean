import TorusFiveArborOffsetOuter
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

def Site (p a h n:ℕ) (A B C:Point) (W:ℤ):Prop:=
  ∃u v:ℤ,Coord p a n A B C u v ∧ u≡W [ZMOD (p:ℤ)^(h+1)]

theorem site (G:Gap p a d A B) (X:Exact p e (B.2-A.2)) (D:e+h<a+d)
    (Q:C.1-A.1≡W*(B.1-A.1) [ZMOD (p:ℤ)^a])
    (R:C.2-A.2≡W*(B.2-A.2) [ZMOD (p:ℤ)^(a+d)])
    (T:Copy p a d C C₁) (n:ℕ):Site p a h n A B C₁ W:=by
  obtain ⟨u,v,⟨L,M⟩,_⟩:=place G Q R T (a+d+n)
  refine ⟨u,v,⟨L,M.of_dvd (pow_dvd_pow _ (by omega))⟩,?_⟩
  have P:=(M.symm.of_dvd (pow_dvd_pow _ (Nat.le_add_right (a+d) n))).trans
    ((T.2.symm.sub_right A.2).trans R)
  have J:=Int.modEq_iff_dvd.mp P
  rw [←sub_mul] at J
  exact Int.modEq_iff_dvd.mpr (remove X ((pow_dvd_pow _ (by omega:h+1+e≤a+d)).trans J))

theorem offset (X:Exact p e (B.2-A.2)) (D:e+h<a+d)
    (Y:Exact p (e+h) (C.2-B.2))
    (Q:C.2-A.2≡W*(B.2-A.2) [ZMOD (p:ℤ)^(a+d)]):Exact p h (W-1):=by
  have J:C.2-B.2≡(W-1)*(B.2-A.2) [ZMOD (p:ℤ)^(a+d)]:=by
    simpa only [sub_mul,one_mul,sub_sub_sub_cancel_right] using Q.sub_right (B.2-A.2)
  constructor
  · apply remove X
    rw [add_comm]
    exact (J.of_dvd (pow_dvd_pow _ D.le)).dvd_iff.mp Y.1
  intro L
  apply Y.2
  apply (J.of_dvd (pow_dvd_pow _ D)).dvd_iff.mpr
  rw [Nat.succ_eq_add_one,show e+h+1=h+1+e by omega,pow_add]
  exact mul_dvd_mul L X.1

theorem leading (X:(p:ℤ)^h∣W) (V:U≡W [ZMOD (p:ℤ)^(h+1)]):
    (p:ℤ)^h∣U ∧ remDigit p h U 0=remDigit p h W 0:=by
  have B:=(V.of_dvd (pow_dvd_pow _ (Nat.le_succ h))).dvd_iff.mpr X
  refine ⟨B,?_⟩
  rw [remDigit,remDigit,sub_zero,sub_zero,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  rw [←Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))
    (a:=(p:ℤ)^h),mul_sub,Int.mul_ediv_cancel' X,Int.mul_ediv_cancel' B,←pow_succ]
  exact Int.modEq_iff_dvd.mp V

#print axioms site
#print axioms offset
#print axioms leading

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
