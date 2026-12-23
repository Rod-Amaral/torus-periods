import TorusFiveLayerSelect
import TorusFivePrimeCost

/-! Extracting compatible partial graphs. -/
namespace Torus.PrimeBudget
open Finset
open scoped Classical
variable {p a k j h m n c D z : ℕ} {S T : Finset (Fin k)} {f : Fin k → Point}

theorem distribute {s t b : ℕ} (hp : 0<p) (hb : 0<b) (n : ℕ)
    (big : b*z<s) (inc : t≤s) (wide : s≤p*t) :
    ∃ z', b*z'<t ∧ cost p (n+1) z ≤ s-t+p*cost p n z' := by
  let z' := max (z/p) (z-(s-t))
  have base : b*(z/p)<t := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [mul_left_comm]
    exact ((Nat.mul_le_mul_left b (Nat.mul_div_le z p)).trans_lt big).trans_le wide
  refine ⟨z',?_,?_⟩
  · have q := Nat.le_mul_of_pos_left (s-t) hb
    dsimp only [z']
    rcases le_total (z-(s-t)) (z/p) with e|e
    · rw [max_eq_left e];exact base
    rw [max_eq_right e,Nat.mul_sub]
    omega
  have eq : z/p ≤ z' := le_max_left _ _
  have sub : z-(s-t) ≤ z' := le_max_right _ _
  have e := Nat.mul_le_mul_left p (monotone hp n eq)
  rw [mul_add] at e
  have h := Nat.le_mul_of_pos_left (z'-z/p) hp
  have u := Nat.div_le_self z p
  rw [cost]
  omega

theorem adjust {b : ℕ} (hD : 0<D) (inc : T ⊆ S) (wide : S.card ≤ p*T.card)
    (rx : funded p a j D f S) (limit : p^j*S.card < (b+1)*D) :
    ∃ E, 0<E ∧ funded p a (j+1) E f T ∧ p^(j+1)*T.card < (b+1)*E := by
  have le : p^j*S.card ≤ p^(j+1)*T.card := by
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ wide
  let diff := p^(j+1)*T.card-p^j*S.card
  have eq : p^j*S.card+diff=p^(j+1)*T.card := by dsimp [diff];omega
  refine ⟨D+diff,by omega,?_,?_⟩
  · intro u hu
    have old := rx u (inc hu)
    have sub : (∑ i∈T.erase u,long p a (f u) (f i)) ≤
        ∑ i∈S.erase u,long p a (f u) (f i) :=
      sum_le_sum_of_subset (erase_subset_erase u inc)
    omega
  rw [mul_add]
  have e := Nat.le_mul_of_pos_left diff (show 0<b+1 by omega)
  omega

#print axioms distribute
#print axioms adjust
end Torus.PrimeBudget
