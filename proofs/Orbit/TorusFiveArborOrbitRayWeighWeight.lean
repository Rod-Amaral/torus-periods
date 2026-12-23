import TorusFiveArborOrbitRayWeighStill
namespace Torus.Duplex.Ridge.Weighted
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]


theorem price_moving (big:17≤q) (xy:x≠y)
    (L:q+1<(live F x P).card+(live F y P).card) (Q:¬Still F x P):
    (2*q+1)*((live F x P).card+(live F y P).card)≤
      (pool F x P).card+(pool F y P).card+2*(q+1)*q:=by
  obtain ⟨A,B,C,D⟩:=moving big xy L Q
  rw [A,B]
  nlinarith only [big,C,D]

theorem weight (F:Board q a (b+1) t) (big:17≤q) (xy:x≠y) (P:ZMod (q^b)):
    (2*q+1)*((live F x P).card+(live F y P).card)≤
      (pool F x P).card+(pool F y P).card+2*(q+1)*q:=by
  by_cases L:q+1<(live F x P).card+(live F y P).card
  · by_cases A:Still F x P
    · by_cases B:Still F y P
      · exact price_dense big xy A B
      rw [add_comm (live F x P).card,add_comm (pool F x P).card]
      exact price_moving big xy.symm (by omega) B
    exact price_moving big xy L A
  have C:=base (F:=F) (P:=P) xy
  have D:=base (F:=F) (P:=P) xy.symm
  have U:=Nat.mul_le_mul_left q (le_of_not_gt L)
  nlinarith only [C,D,U]

theorem bound_next (F:Board q a (b+1) t) (big:17≤q):
    q*t≤2^a+(q+1)*(q^(b+1)-t):=by
  have xy:(0:ZMod 2)≠1:=by decide
  have C:=pool_tally F xy
  have D:=pool_tally F xy.symm
  have U:=sum_le_sum (s:=univ) (fun P _=>weight F big xy P)
  rw [←mul_sum,sum_add_distrib,tally,tally,sum_add_distrib,sum_add_distrib,
    sum_const,card_univ,ZMod.card,smul_eq_mul] at U
  have H:q*t+(q+1)*t≤2^a+(q+1)*q^(b+1):=by
    rw [pow_succ]
    nlinarith only [C,D,U]
  rw [Nat.mul_sub]
  omega

end
end Torus.Duplex.Ridge.Weighted
