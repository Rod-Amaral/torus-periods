import TorusFiveArborPoolLift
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

theorem slope {g:ι→ℕ} (K:0<k) (N:¬F₀ i≡F₀ j [ZMOD p])
    (H:Line (p^k) (p^(k+h)) (high p k z (F₀ i) (g i))
      (high p k z (F₀ j) (g j)) (high p k z (F₀ l) (g l))):
    ∃t c,On p k F₀ (fun i=>↑(g i)) i t c ∧ On p k F₀ (fun i=>↑(g i)) j t c ∧
      On p k F₀ (fun i=>↑(g i)) l t c:=by
  obtain ⟨x₁,y₁,z₁,w₁,A,B,C,D,T⟩:=exactFlat H
  rw [Nat.cast_pow] at A B C D
  have U:=(B.of_dvd (pow_dvd_pow _ (Nat.le_add_right k h))).trans
    ((low _ _ _ _ _).sub (low _ _ _ _ _))
  have V:=(D.of_dvd (pow_dvd_pow _ (Nat.le_add_right k h))).trans
    ((low _ _ _ _ _).sub (low _ _ _ _ _))
  have P:¬(p:ℤ)∣y₁:=fun Q=>N (Int.modEq_iff_dvd.mpr
    ((U.of_dvd (dvd_pow_self _ K.ne')).dvd_iff.mp Q))
  obtain ⟨v,R⟩:=Pencil.inverse P k
  have J:x₁≡x₁*v*y₁ [ZMOD (p:ℤ)^k]:=by
    convert (R.mul_left x₁).symm using 1 <;>ring
  have L:z₁≡x₁*v*w₁ [ZMOD (p:ℤ)^k]:=by
    have Q:x₁*v*w₁=z₁*(y₁*v):=by linear_combination v*T
    rw [Q]
    simpa only [mul_one] using (R.mul_left z₁).symm
  let G:ι→ℤ:=fun i=>↑(g i)
  have Z:Offset.Pool.Full.Meet p k F₀ G i j (x₁*v):=A.symm.trans (J.trans (U.mul_left _))
  have W:Offset.Pool.Full.Meet p k F₀ G i l (x₁*v):=C.symm.trans (L.trans (V.mul_left _))
  exact ⟨_,_,by simp [On,G],Z.touch,W.touch⟩

#print axioms slope

end Lift

end SectionLine

end Torus.Compression
