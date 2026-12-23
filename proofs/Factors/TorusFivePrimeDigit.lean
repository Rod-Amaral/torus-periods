import TorusFloor

/-! Follow a largest class of the next digit. -/
namespace Torus.PrimeBudget
open Finset
variable {p k j : ℕ}

def share (p : ℕ) (g : Fin k → ℤ) (j : ℕ) (S : Finset (Fin k)) :=
  ∀ i ∈ S, ∀ v ∈ S, (p:ℤ)^j ∣ g v-g i

theorem choose (hp : 0<p) {g : Fin k → ℤ} {S : Finset (Fin k)}
    (pos : 0<S.card) (sg : share p g j S) :
    ∃ T ⊆ S, S.card ≤ p*T.card ∧ share p g (j+1) T ∧
      ∀ i ∈ T, ∀ v ∈ S, v ∉ T → ¬ (p:ℤ)^(j+1) ∣ g v-g i := by
  obtain ⟨u,hu⟩ := card_pos.mp pos
  let z (i : Fin k) := (g i-g u)/(p:ℤ)^j
  have fact (i) (hi : i∈S) : g i-g u=(p:ℤ)^j*z i := (Int.mul_ediv_cancel' (sg u hu i hi)).symm
  have pp : 0<(p:ℤ) := by omega
  let digit (i : Fin k) : Fin p :=
    ⟨(z i % p).toNat, by have := Int.emod_lt_of_pos (z i) pp; omega⟩
  have eq (i) (hi : i∈S) (v) (hv : v∈S) :
      (p:ℤ)^(j+1) ∣ g v-g i ↔ digit i=digit v := by
    rw [show g v-g i = (p:ℤ)^j*(z v-z i) by rw [mul_sub,←fact v hv,←fact i hi];ring,
      pow_succ,Int.mul_dvd_mul_iff_left (by positivity),←Int.modEq_iff_dvd, Fin.ext_iff]
    change z i % p = z v % p ↔ (z i % p).toNat=(z v % p).toNat
    have := Int.emod_nonneg (z i) pp.ne'
    have := Int.emod_nonneg (z v) pp.ne'
    omega
  let C (d : Fin p) := S.filter fun i => digit i=d
  obtain ⟨d,_,maxi⟩ := exists_max_image univ (fun d => (C d).card)
    (show (univ : Finset (Fin p)).Nonempty from ⟨⟨0,hp⟩,mem_univ _⟩)
  refine ⟨C d,filter_subset _ _,?_,?_,?_⟩
  · have total : S.card = ∑ d, (C d).card :=
      card_eq_sum_card_fiberwise (f:=digit) (fun i _ => mem_univ _)
    rw [total]
    simpa using sum_le_card_nsmul univ (fun e => (C e).card) (C d).card maxi
  · intro i hi v hv
    obtain ⟨si,di⟩ := mem_filter.mp hi
    obtain ⟨sv,dv⟩ := mem_filter.mp hv
    exact (eq i si v sv).mpr (di.trans dv.symm)
  intro i hi v hv no he
  obtain ⟨si,di⟩ := mem_filter.mp hi
  exact no (mem_filter.mpr ⟨hv, ((eq i si v hv).mp he).symm.trans di⟩)

#print axioms choose
end Torus.PrimeBudget
