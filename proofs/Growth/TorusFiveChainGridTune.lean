import TorusFiveChainGridFrame
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

variable {B:Board} {i j k:I23} {t x y:ℤ}

def primeAct (B:Board) (t b c:ℤ) (even:t%2=0) :=
  B.twist (1-b*t) b (-(c*(t/2))) (1+2*c)
    (by have h:t=2*(t/2):=by omega
        rw [show b*t=2*(b*(t/2)) by linear_combination b*h];omega) (by omega)

theorem before (B:Board) (t b c:ℤ) (h:t%2=0) (k:I23) :
    (primeAct B t b c h).x k=B.x k+b*(B.y k-t*B.x k) ∧
    (primeAct B t b c h).y k=B.y k+2*c*(B.y k-t*B.x k):=by
  constructor
  · change (1-b*t)*B.x k+b*B.y k=_
    ring
  change 4*(-(c*(t/2)))*B.x k+(1+2*c)*B.y k=_
  have e:t=2*(t/2):=by omega
  linear_combination 2*c*B.x k*e

theorem fixedAt (a:B.At i x y) (q:t*x=y) (b c:ℤ) (e:t%2=0) :
    (primeAct B t b c e).At i x y:=by
  have E:t=2*(t/2):=by omega
  have g:B.y i-t*B.x i ≡ 0 [ZMOD 32]:=by
    have r:=(a.1.mul_left' (c:=2)).mul_left (t/2)
    rw [←mul_assoc,←mul_assoc,show t/2*2=t by omega,q] at r
    simpa using (a.2.of_dvd (by decide:(32:ℤ)∣64)).sub r
  rw [Board.At,(before _ _ _ _ e i).1,(before _ _ _ _ e i).2]
  constructor
  · simpa using a.1.add ((g.of_dvd (by decide:(16:ℤ)∣32)).mul_left b)
  simpa [mul_assoc,mul_left_comm,mul_comm] using a.2.add ((g.mul_left' (c:=2)).mul_left c)

theorem tune (a:B.At i 0 0) (b:B.At j 1 t) (e:t%2=0)
    (k:I23) (f l:ℤ) (r:B.y k-t*B.x k=f*l) (odd:l%2=1)
    (u v:ℤ) (sx:f∣u-B.x k) (sy:2*f∣v-B.y k) :
    ∃A:Board,Aligned B A ∧ A.At i 0 0 ∧ A.At j 1 t ∧ A.At k u v:=by
  obtain ⟨p,hp⟩:=sx
  obtain ⟨q,hq⟩:=sy
  obtain ⟨z,H⟩:=unit64 _ odd
  let A:=primeAct B t (p*z) (q*z) e
  refine ⟨A,aligned_twist _ _ _ _ _ _ _,fixedAt a (mul_zero _) _ _ _,
    fixedAt b (mul_one _) _ _ _,?_⟩
  have G:=before B t (p*z) (q*z) e k
  rw [Board.At,G.1,G.2,r]
  constructor
  · have m:=((H.of_dvd (by decide:(16:ℤ)∣64)).mul_left (f*p)).add_left (B.x k)
    rw [mul_one,show B.x k+f*p=u by omega] at m
    convert m using 1;ring
  have m:=(H.mul_left (2*f*q)).add_left (B.y k)
  rw [mul_one,show B.y k+2*f*q=v by omega] at m
  convert m using 1;ring

theorem tune_mod (a:B.At i 0 0) (b:B.At j 1 t) (e:t%2=0)
    (k:I23) (f:ℤ) (r:B.y k-t*B.x k ≡ f [ZMOD 2*f]) :
    ∃A:Board,Aligned B A ∧ A.At i 0 0 ∧ A.At j 1 t ∧
      A.At k (B.x k%f) (t*(B.x k%f)+f):=by
  obtain ⟨w,hw⟩:=Int.modEq_iff_dvd.mp r
  have hx:=Int.emod_add_mul_ediv (B.x k) f
  refine tune a b e k f (1-2*w) (by linear_combination -hw) (by omega) _ _
    ⟨-(B.x k/f),by linear_combination hx⟩ ⟨w-t/2*(B.x k/f),?_⟩
  have z:t=2*(t/2):=by omega
  linear_combination hw+t*hx-f*(B.x k/f)*z

#print axioms tune_mod
end

end Torus.Chain
