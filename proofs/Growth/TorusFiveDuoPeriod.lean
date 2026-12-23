import TorusFiveDuoTwice
namespace Torus.Mirror.Spin.Duo
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

open Torus.Chord Torus.Stack Torus.Strips Torus.Distribution
variable {c q:ℕ}

theorem first_at (hc:1<c) (co:c.Coprime p)
    (e:(exactFormula (c*p)).factorization p≤k) :
    firstFull (c*p)≤firstFull c*p^k:=by
  have hp:=Tree.prime p
  have pos:=first_pos c
  have size:1<c*p^1:=by rw [pow_one];exact hc.trans_le (Nat.le_mul_of_pos_right _ hp.pos)
  have size':1<c*p:=by rwa [pow_one] at size
  have r:0<c:=by omega
  have v:=((test r co k).mpr e).up hp r pos (first_co hc co) size (le_refl k)
  rw [pow_one,full_first hc] at v
  have t:=Nat.mul_pos pos (Nat.pow_pos hp.pos (n:=k))
  exact (first_least size').2 ⟨t,(v.trans (by ring:p*(2*c)=2*(c*p))) ▸ (tau_isGreatest size' t).1⟩

theorem jump (hc:1<c) (co:c.Coprime p) (odd:2<p) (room:2*c≤p^2)
    (e:firstFull c*p^2<firstFull (c*p)) :
    (exactFormula (c*p)).factorization p=3:=by
  have high:=Stack.upper (by omega:0<c) co odd (j:=1) room
  have low:¬(exactFormula (c*p)).factorization p≤2:=fun w=>e.not_ge (first_at hc co w)
  omega

theorem single_prime (hq:q.Prime) (big:43≤q) : firstFull (2*q)=2*q^2:=by
  have co:=(Nat.coprime_primes Nat.prime_two hq).mpr (show 2<q by omega).ne
  have ord:Ordered [q]:=by simp [Ordered,hq,big]
  have z:=cheaper (by decide:1<2) ord (by simpa using co) (by simp [Spaced];omega)
  simpa only [two,List.prod_cons,List.prod_nil,mul_one] using z

#print axioms first_at
#print axioms jump
#print axioms single_prime

end
end Torus.Mirror.Spin.Duo
