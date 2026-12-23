import TorusFiveArborOrbitRayCastleOrdered
namespace Torus.High
open Digits Ovals Finset Extension Near Tall
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z:ℕ}


def split_count (r t c:ℕ):=(r*t-c+(r-2))/(r-1)
def demand (r t c n:ℕ):=t+split_count r t c*(n-1)

theorem split_budget (R:2≤r) (T:t≤c) (N:0<n):
    ∃u v:ℕ,u+v=t ∧ u*r+v≤c ∧ u+v*n=demand r t c n:=by
  let v:=split_count r t c
  have E:0<r-1:=by omega
  have L:v≤t:=by
    apply (Nat.div_le_iff_le_mul E).mpr
    rw [Nat.mul_sub t r 1,mul_one,mul_comm t r]
    have :=Nat.le_mul_of_pos_left t (by omega:0<r)
    omega
  have M:r*t-c≤v*(r-1):=by
    have H:r*t-c+(r-2)<(v+1)*(r-1):=(Nat.div_lt_iff_lt_mul E).mp (Nat.lt_succ_self _)
    rw [add_mul,one_mul] at H
    omega
  refine ⟨t-v,v,by omega,?_,?_⟩
  · rw [Nat.sub_mul,mul_comm t r]
    rw [Nat.mul_sub,mul_one] at M
    have :=Nat.le_mul_of_pos_right v (by omega:0<r)
    omega
  have :=Nat.le_mul_of_pos_right v N
  change _=t+v*(n-1)
  rw [Nat.mul_sub,mul_one]
  omega

theorem upper_from_fits (Q:q.Prime) (A:0<a) (P:p.Prime) (R:2≤r)
    (qr:(r*p).Coprime q) (large:2*(r*q^a)<p) (T:p+1≤q^(k+1))
    (F:Fits r p (r*(p+1)-q^(k+1)-1) (demand r (p+1) (q^(k+1)) (q^a))):
    (exactFormula (r*q^a*p)).factorization q≤target q a k:=by
  have Y:=Nat.pow_pos Q.pos (n:=a)
  have :=Nat.le_mul_of_pos_right r Y
  have W:=reserve_of_fits P (by omega) (by unfold demand;omega) F
  obtain ⟨u,v,G,B,S⟩:=split_budget R T Y
  rw [←S] at W
  exact reserve_upper Q A P (by omega) qr
    (Nat.coprime_of_lt_prime (by omega) (by omega) P).symm large (by omega) (by omega) G B W
end Torus.High
