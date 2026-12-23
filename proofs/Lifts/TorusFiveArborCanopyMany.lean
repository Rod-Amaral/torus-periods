import TorusFiveArborCanopySum
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

theorem half (O:2<p) (A:2≤a) (H:Feasible p (a+1) n z) (L:S⊆range (p^(a+1)))
    (Q:Safe p (a+1) d z S) (K:Together p d z S) : 2*S.card < p^(a+1) := by
  have B:=massStrong H L Q K
  rw [add_mul] at B
  have V:2*S.card ≤ p^(a+1):=by
    by_cases Y:S.card≤p^a
    · rw [pow_succ']
      exact Nat.mul_le_mul O.le Y
    have D:=Nat.mul_le_mul_right (S.card-p^a) A
    rw [Nat.mul_sub,Nat.mul_sub] at D
    rw [Nat.sub_mul] at B
    rw [pow_succ']
    have G:=Nat.mul_le_mul_right (p^a) O.le
    omega
  obtain ⟨q,E⟩:=((prime p).odd_of_ne_two O.ne').pow (n:=a+1)
  omega

theorem cover (H:Feasible p (a+1) n z) {ι:Type} {U:Finset ι} {g:ι→Finset ℕ}
    (L:∀i∈U,g i⊆range (p^(a+1))) (Q:∀i∈U,Safe p (a+1) d z (g i))
    (K:∀i∈U,Together p d z (g i)) :
    a*(U.biUnion g).card ≤ U.card*((p-2+a)*p^a) := by
  calc
    _ ≤ a*∑i∈U,(g i).card:=Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑_i∈U,(p-2+a)*p^a := by
      rw [mul_sum]
      exact sum_le_sum fun i I=>massStrong H (L i I) (Q i I) (K i I)
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem number (H:Feasible p (a+1) n z) {ι:Type} {U:Finset ι} {g:ι→Finset ℕ}
    (L:∀i∈U,g i⊆range (p^(a+1))) (Q:∀i∈U,Safe p (a+1) d z (g i))
    (K:∀i∈U,Together p d z (g i)) (C:range (p^(a+1))⊆U.biUnion g) :
    a*p ≤ U.card*(p-2+a) := by
  have Z:=(Nat.mul_le_mul_left a (card_le_card C)).trans (cover H L Q K)
  rw [card_range,pow_succ',←mul_assoc,←mul_assoc] at Z
  exact Nat.le_of_mul_le_mul_right Z (Nat.pow_pos (prime p).pos)

end Torus.Chain.Canopy
