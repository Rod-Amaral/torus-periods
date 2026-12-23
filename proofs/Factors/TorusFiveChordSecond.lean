import TorusFiveChordPair
import TorusFiveOrbitAll
import TorusFiveUnitaryFactor
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)
open Torus.Stack Torus.Strips Torus.Distribution
variable {a b c d r p q n:ℕ} {l:List ℕ}

theorem second (hc:0<c) (hq:q.Prime) (hp:p.Prime) (lt:q<p)
    (wide:6400000000≤q*p) (room:2*(c*p)≤q^2) :
    (exactFormula (c*q*p)).factorization q=3 := by
  have sm:c<q:=by
    by_contra! h
    nlinarith [hq.two_le,hp.pos]
  have odd:2<q:=by
    by_contra! e
    have :=Nat.mul_le_mul_right p hc
    nlinarith
  have cp:c.Coprime p:=(hp.coprime_iff_not_dvd.mpr (fun x=>by
    have := Nat.le_of_dvd hc x;omega)).symm
  have cq:c.Coprime q:=(hq.coprime_iff_not_dvd.mpr (fun x=>by
    have := Nat.le_of_dvd hc x;omega)).symm
  let _:Fact q.Prime:=⟨hq⟩
  have high:=Stack.upper (Nat.mul_pos hc hp.pos)
    (cq.mul_left ((Nat.coprime_primes hp hq).mpr lt.ne')) odd (j:=1) room
  rw [mul_right_comm c p q] at high
  apply le_antisymm high
  have b:=hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  have f:=coprime_period_dvd b hc (cq.mul_right cp).symm
  rw [Bridge.product_rule hq hp lt.le wide,Bridge.productRule,ite_eq_right lt.ne,
    ite_eq_right odd.ne',Bridge.prediction,mul_comm (q*p) c,←mul_assoc c] at f
  have s:2≤Nat.clog q (p+1):=by
    have v := Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1) (y:=1)
    rw [pow_one] at v;omega
  have n:=((all_widths (c*q*p) (by nlinarith [Nat.mul_le_mul_left c hq.two_le,hp.two_le])).1.1)
  have j:=((setPeriod_iff (by nlinarith [Nat.mul_le_mul_left c hq.two_le,hp.two_le])).mp n).1
  exact (hq.pow_dvd_iff_le_factorization j.ne').mp ((pow_dvd_pow q
    (by omega:3≤1+Nat.clog q (p+1))).trans ((dvd_mul_right _ _).trans f))

#print axioms second
end
end Torus.Chord
