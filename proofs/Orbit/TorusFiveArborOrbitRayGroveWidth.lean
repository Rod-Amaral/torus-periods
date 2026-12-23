import TorusFiveArborOrbitRayGroveGap
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}

open Duplex.Ridge.Palette
variable {w f g e N:ℕ}


def Ordered (r:ℕ):Prop:=∀l∈r.primeFactors,prior r l<l

theorem prior_bound (D:l∈r.primeFactors):2*prior r l≤r:=by
  obtain ⟨L,V,N⟩:=Nat.mem_primeFactors.mp D
  let S:=r.primeFactors.filter (·<l)
  have Y:l∉S:=fun H=>(mem_filter.mp H).2.false
  have H:insert l S⊆r.primeFactors:=insert_subset D (filter_subset _ _)
  have X:=width_sub (r:=r) H
  rw [show width r r.primeFactors=r from (Nat.prod_primeFactors_pow_factorization N).symm,
    width,prod_insert Y] at X
  have U:=Nat.le_self_pow (L.factorization_pos_of_dvd N V).ne' l
  exact (Nat.mul_le_mul_right _ (L.two_le.trans U)).trans X

theorem scale_fit (L:l.Prime) (R:2≤r) (A:prior r l<l)
    (B:2*prior r l≤r) (F:close (4*r) (r*x) ((r+1)*l^j))
    (G:close (4*r) (r*y) ((r+1)*l^j)) (H:x≤t):
    y*prior r l≤l^Nat.clog l t:=by
  have K:=(sufficient R F (Nat.pow_pos L.pos)).1.trans_le H
  have U:=(sufficient R G (Nat.pow_pos L.pos)).2
  have V:j+1≤Nat.clog l t:=by
    by_contra! h
    exact K.not_ge ((Nat.clog_le_iff_le_pow L.one_lt).mp (by omega))
  apply le_trans _ (Nat.pow_le_pow_right L.pos V)
  rw [pow_succ]
  apply Nat.le_of_mul_le_mul_left _ (show 0<r by omega)
  have T:=Nat.mul_le_mul_right (prior r l) U
  have X:=Nat.mul_le_mul_right (l^j) B
  have Y:=Nat.mul_le_mul_right (r*l^j) (show prior r l+1≤l from A)
  nlinarith only [T,X,Y]
end Torus.High
