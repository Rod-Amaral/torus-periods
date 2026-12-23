import TorusFiveGainMove
import TorusFivePrimeCubes
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {r i j k l:ZMod p} {c:ℤ}

variable {b:ℕ}

theorem Cascade.realize (ha:0<a) (odd:2<p) (ne:p≠5) (b:ℕ) :
    ∃ z, Feasible p (a+2*b) (heightIndex p a+5*b) z ∧ Cascade p a b z := by
  induction b with
  | zero =>
    obtain ⟨z,h⟩ := attained p ha
    exact ⟨z,h,.stop⟩
  | succ b ih =>
    obtain ⟨z,h,C⟩ := ih
    obtain ⟨E⟩ := Pad.head odd ne
    have := index_le p ha
    obtain ⟨v,e⟩ := Nat.exists_eq_succ_of_ne_zero (show heightIndex p a+5*b≠0 by omega)
    rw [e] at h
    rw [show a+2*(b+1)=a+2*b+2 by omega,show heightIndex p a+5*(b+1)=5+v+1 by omega]
    exact ⟨_,Pad.prepend E z h (by omega),Pad.cascade E C⟩

theorem cascade_threshold (ha:1<a) (odd:2<p) (ne:p≠5) :
    (∃ z, Feasible p (a+2*b) n z ∧ Cascade p a b z) ↔ heightIndex p a+5*b≤n := by
  constructor
  · rintro ⟨_,h,C⟩
    exact C.bound odd ha h
  intro le
  obtain ⟨z,h,C⟩ := Cascade.realize (show 0<a by omega) odd ne b
  exact ⟨z,h.raise_height le,C⟩

theorem pair_blocks (ha:2≤a) (odd:2<p) (ne:p≠5) :
    (∃ z, Feasible p a n z ∧ Cascade p (2+a%2) ((a-2)/2) z) ↔
      5*a/2≤n := by
  have sq : heightIndex p 2=5 := by
    rw [heightIndex,formula_odd_square p (prime p) odd, (prime p).factorization_pow]
    simp
  have cube : heightIndex p 3=7 := by
    rw [heightIndex,formula_all_prime_cubes (prime p),Nat.factorization_pow_self (prime p),
      cubeExponent,ite_eq_right odd.ne',ite_eq_right ne]
  have e := cascade_threshold (a:=2+a%2) (b:=(a-2)/2) (n:=n) (by omega) odd ne
  rw [show 2+a%2+2*((a-2)/2)=a by omega] at e
  rw [e]
  rcases show 2+a%2=2 ∨ 2+a%2=3 by omega with h|h
  · rw [h,sq];omega
  rw [h,cube];omega

#print axioms cascade_threshold
#print axioms pair_blocks
end Torus.Pencil
