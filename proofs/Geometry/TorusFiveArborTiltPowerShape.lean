import TorusFiveArborTiltShape
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy
variable [Fact p.Prime]
local notation "F" => ZMod p

theorem shape_step (small:d*d<p) (hm:p≤m) (A:Abundant (p*m) k d f V)
    (ih:∀{g:ι→Point} {W:Finset ι},Abundant m k d g W → Shape p m k g W):
    Shape p (p*m) k f V:=by
  have P:0<p:=(Fact.out (p:=p.Prime)).pos
  have D:d<p:=by nlinarith
  have L (t c:ℤ):=Shape.lift t c (P.trans_le hm) A (ih (project_abundant (P.trans_le hm) A t c))
  have C:Shape p p (m*k) f V:=splitOne ⟨project_size (P.trans_le hm) A.1,by
    rw [←mul_assoc];exact A.2⟩ small
  obtain ⟨w,W,B,c,Q⟩:=C.block A D
  obtain ⟨v,E,U⟩:=L 0 c
  have K:∀y:F,w y=m*v y:=by
    have H (y:F) (_:y∈univ):w y≤m*v y:=by
      rw [←Q y]
      exact (U y).2.1
    have F₀:(∑y,w y)=∑y,m*v y:=by rw [←mul_sum,E,W]
    exact fun y=>(sum_eq_sum_iff_of_le H).mp F₀ _ (mem_univ y)
  refine ⟨v,E,fun y t b=>?_⟩
  obtain ⟨u,_,G⟩:=L t b
  apply (G y).1.trans
  have Z: m*u y≤m*v y+d:=by
    rw [←K]
    exact (G y).2.2.trans (Nat.add_le_add_right (B y t b) _)
  by_contra! h
  have T:=Nat.mul_le_mul_left m (show v y+1≤u y by omega)
  rw [mul_add,mul_one] at T
  omega

theorem shapePower (small:d*d<p) (H:Abundant (p^(a+1)) k d f V):
    Shape p (p^(a+1)) k f V:=by
  induction a generalizing f V with
  | zero=>
    rw [pow_one] at H ⊢
    exact splitOne H small
  | succ a ih=>
    rw [pow_succ'] at H ⊢
    exact shape_step small (Nat.le_self_pow (Nat.succ_ne_zero a) p) H (fun G=>ih G)

#print axioms shapePower

end Energy

end Torus.Projection
