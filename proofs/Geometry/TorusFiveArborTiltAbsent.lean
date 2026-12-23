import TorusFiveArborTiltResidue
namespace Torus.Pencil.Rows
open Finset Polynomial Torus.Tree
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

theorem fullWithZero :
    factors (univ:Finset (ZMod p)) id=1-X^(p-1):=by
  rw [←full_prod]
  have E:(univ:Finset (ZMod p))=insert 0 (units p):=by
    ext x; simp [mem_units, or_not]
  rw [E,factors,prod_insert (by simp [mem_units])]
  simp [factors]

omit [Fintype ι] in
theorem absent (s : Finset ι) (g : ι → ZMod p) (inj : Set.InjOn g ↑s)
    {n : ℕ} (size : n + s.card = p+1) (hn : n < p-1) :
    h s g n = 0 := by
  let t := univ \ s.image g
  let A := factors s g
  let B := factors t id
  have sub : s.image g ⊆ univ := subset_univ _
  have he : B * A = 1 - X^(p-1) := by
    have eq : A = factors (s.image g) id := by
      unfold A factors
      rw [prod_image inj]
      rfl
    rw [eq,← fullWithZero]
    exact prod_sdiff sub
  have hv : X^(p-1) ∣ A^p - 1 :=
    dvd_trans (pow_dvd_pow _ (Nat.sub_le _ _)) (vanish s g)
  have div : X^(p-1) ∣ A^(p-1)-B := by
    have m : X^(p-1) ∣ B*A - 1 := by rw [he,sub_right_comm,sub_self,zero_sub];simp
    have e : A^(p-1)-B = B * (A^p - 1) - (B*A - 1)*A^(p-1) := by
      rw [sub_mul,one_mul,mul_assoc B A,← pow_succ',Nat.sub_one_add_one (prime p).ne_zero]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hv _) (dvd_mul_of_dvd_left m _)
  have lo := X_pow_dvd_iff.mp div n hn
  have bl : B.natDegree < n := by
    apply (deg_factors t id).trans_lt
    unfold t
    rw [card_sdiff_of_subset sub,card_univ,ZMod.card,card_image_of_injOn inj]
    have := card_le_univ (s.image g)
    rw [ZMod.card,card_image_of_injOn inj] at this
    omega
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt bl,sub_zero] at lo
  exact lo

#print axioms absent

end
end Torus.Pencil.Rows
