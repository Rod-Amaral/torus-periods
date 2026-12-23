import TorusFiveShareFull
namespace Torus.Block.Share
open Digits Interleave Refine Pencil
variable {a b d m n k p q t j r l x y h:ℕ} {z:ℕ → ℤ}


theorem step (hq:q.Prime) (ha:0<a) (hp:p.Prime) (big:12*q+4≤p)
    (room:p≤q*(q^(Nat.clog q (p+1)-1)/2))
    (eq:heightIndex q (a+1)=heightIndex q a + 2) :
    (exactFormula (q^(a+1)*p)).factorization q =
      heightIndex q (a+1)+(Nat.clog q (p+1)-1) := by
  let : Fact q.Prime:=⟨hq⟩
  have E:=full ha hp (by omega) ((Nat.coprime_primes hp hq).mpr (by omega))
    (by rw [pow_one];omega) room
  apply (exact_iff hq (by omega:0<a+1) hp (.inr big)).mpr
  rw [eq,add_comm (heightIndex q a) 2,add_comm a 1]
  exact E

theorem cube_small (hq:q.Prime) (odd:2<q) (ne:q≠5) (hp:p.Prime) (big:12*q+4≤p)
    (room:p≤q*(q^(Nat.clog q (p+1)-1)/2)) :
    (exactFormula (q^3*p)).factorization q = cubeExponent q+(Nat.clog q (p+1)-1) := by
  have h2 : heightIndex q 2=5 := by
    rw [heightIndex,formula_odd_square q hq odd,Nat.factorization_pow_self hq]
  have h3 : heightIndex q 3=cubeExponent q := by
    rw [heightIndex,formula_all_prime_cubes hq,Nat.factorization_pow_self hq]
  rw [←h3]
  apply step hq (by decide:0<2) hp big room
  change heightIndex q 3=heightIndex q 2+2
  rw [h2,h3,cubeExponent,ite_eq_right odd.ne',ite_eq_right ne]

theorem cube (hq:q.Prime) (odd:2<q) (hp:p.Prime) (big:12*q+4≤p)
    (range:p≤q*(q/2) ∨ q^2<p) :
    (exactFormula (q^3*p)).factorization q = cubeExponent q+(Nat.clog q (p+1)-1) := by
  by_cases e:2*q^2≤p
  · exact Block.cube hq odd hp big e
  have n5 : 5≤q := by
    by_contra! h
    have := Nat.pow_le_pow_left (show q≤4 by omega) 2
    omega
  by_cases ne:q=5
  · subst q;norm_num at e;omega
  apply cube_small hq odd ne hp big
  have wide:=Nat.le_pow_clog hq.one_lt (p+1)
  rcases range with sm|lg
  · have l:2≤Nat.clog q (p+1):=by
      by_contra! bad
      have u:=Nat.pow_le_pow_right hq.pos (show Nat.clog q (p+1) ≤ 1 by omega)
      rw [pow_one] at u
      omega
    apply sm.trans (Nat.mul_le_mul_left q (Nat.div_le_div_right ?_))
    simpa using Nat.pow_le_pow_right hq.pos (show 1≤Nat.clog q (p+1)-1 by omega)
  have l:3≤Nat.clog q (p+1):=by
    by_contra! bad
    have u:=Nat.pow_le_pow_right hq.pos (show Nat.clog q (p+1) ≤ 2 by omega)
    omega
  have b:=Nat.pow_le_pow_right hq.pos (show 2≤Nat.clog q (p+1)-1 by omega)
  have t:=Nat.mul_le_mul_left q (show 4≤q by omega)
  rw [sq] at b
  rw [sq] at e
  rw [show 2*(q*q)=q*(2*q) by ring] at e
  exact le_trans (le_of_not_ge e) (Nat.mul_le_mul_left q (by omega))

#print axioms step
#print axioms cube
end Torus.Block.Share
