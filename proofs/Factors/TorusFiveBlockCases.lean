import TorusFiveBlockSeeds
import TorusFiveGridCert

namespace Torus.Block
open Pencil
variable {q a p : ℕ}

set_option maxHeartbeats 2500000 in
theorem third : Nonempty (Seed 3 2 5) := by
  let f : Fin 18 → Point := GridCert.pt #[(0,0),(0,1),(1,108),(1,109),(2,54),(2,55),
    (3,225),(3,226),(4,27),(4,28),(5,171),(5,172),(6,63),(6,64),(7,72),(7,73),(8,9),(8,10)]
  have check : ∀ i j k, i≠j → i≠k → j≠k →
      GridCert.clears 9 243 (f i) (f j) (f k) = true := by unfold f;decide +kernel
  refine ⟨⟨f,?_,?_⟩⟩
  · intro i j k ij ik jk L
    obtain ⟨l,m,r,s,lx,ly,mx,my⟩ := L
    exact GridCert.excludes (check i j k ij ik jk)
      ⟨l*r,l*s,m*r,m*s,lx.symm,ly.symm,mx.symm,my.symm,by ring⟩
  unfold f
  decide +kernel

theorem single_jump (hq : q.Prime) (odd : 2<q) (ha : 0<a) (hp : p.Prime)
    (big : 12*q+4≤p) (eq : heightIndex q (a+1) = heightIndex q a+3) :
    (exactFormula (q^(a+1)*p)).factorization q = heightIndex q (a+1)+(Nat.clog q (p+1)-1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨A⟩ := single odd
  rw [add_comm a 1] at eq ⊢
  exact jump A ha hp (.inr big) (by rw [pow_one];omega) (by omega)

theorem double_jump (hq : q.Prime) (odd : 2<q) (ne : q≠5) (ha : 0<a) (hp : p.Prime)
    (big : 12*q+4≤p) (many : 2*q^2≤p) (eq : heightIndex q (a+2) = heightIndex q a+5) :
    (exactFormula (q^(a+2)*p)).factorization q = heightIndex q (a+2)+(Nat.clog q (p+1)-1) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have seed : Nonempty (Seed q 2 5) := by
    by_cases large : 7≤q
    · exact double large
    have n4 : q≠4 := by rintro rfl;exact (by decide : ¬ Nat.Prime 4) hq
    have n6 : q≠6 := by rintro rfl;exact (by decide : ¬ Nat.Prime 6) hq
    rw [show q=3 by omega]
    exact third
  obtain ⟨A⟩ := seed
  rw [add_comm a 2] at eq ⊢
  exact jump A ha hp (.inr big) many (by omega)

theorem square (hq : q.Prime) (odd : 2<q) (hp : p.Prime) (big : 12*q+4≤p) :
    (exactFormula (q^2*p)).factorization q = 5+(Nat.clog q (p+1)-1) := by
  have h1 : heightIndex q 1=2 := by
    rw [heightIndex,pow_one,formula_odd_prime q hq odd,Nat.factorization_pow_self hq]
  have h2 : heightIndex q 2=5 := by
    rw [heightIndex,formula_odd_square q hq odd,Nat.factorization_pow_self hq]
  rw [←h2]
  exact single_jump hq odd (by decide : 0<1) hp big (by rw [h1];exact h2)

theorem cube (hq : q.Prime) (odd : 2<q) (hp : p.Prime) (big : 12*q+4≤p) (many : 2*q^2≤p) :
    (exactFormula (q^3*p)).factorization q = cubeExponent q+(Nat.clog q (p+1)-1) := by
  have h1 : heightIndex q 1=2 := by
    rw [heightIndex,pow_one,formula_odd_prime q hq odd,Nat.factorization_pow_self hq]
  have h2 : heightIndex q 2=5 := by
    rw [heightIndex,formula_odd_square q hq odd,Nat.factorization_pow_self hq]
  have h3 : heightIndex q 3=cubeExponent q := by
    rw [heightIndex,formula_all_prime_cubes hq,Nat.factorization_pow_self hq]
  rw [←h3]
  by_cases ne : q=5
  · exact single_jump hq odd (by decide : 0<2) hp big (by rw [h2]; rw [ne] at h3 ⊢;exact h3)
  exact double_jump hq odd ne (by decide : 0<1) hp big many (by
    rw [h1]
    rw [cubeExponent,ite_eq_right odd.ne',ite_eq_right ne] at h3
    exact h3)

#print axioms third
#print axioms single_jump
#print axioms double_jump
#print axioms square
#print axioms cube
end Torus.Block
