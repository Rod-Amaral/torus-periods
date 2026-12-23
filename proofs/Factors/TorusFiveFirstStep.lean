import TorusFiveFirstBase
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

theorem ordered (hm:0<m) :
    ∃ n, 0<n ∧ n≤price m ∧ tau m n=2*m ∧ ∀ q:ℕ,q.Prime → q∣n → q∣m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h1:m=1
    · subst m
      have h := tau_full_period stabilize 1 (by decide)
      simp [period] at h
      exact ⟨1,by decide,by simp [price,charge],by simpa using h,fun _ _ d => d⟩
    obtain ⟨x,hx,dx⟩ := Nat.exists_prime_and_dvd h1
    have non : m.primeFactors.Nonempty := ⟨x,Nat.mem_primeFactors.mpr ⟨hx,dx,hm.ne'⟩⟩
    let p := m.primeFactors.max' non
    have mem : p∈m.primeFactors := max'_mem _ _
    have all : ∀ q∈m.primeFactors, q≤p := fun _ h => le_max' _ _ h
    obtain ⟨hp,dp,mz⟩ := Nat.mem_primeFactors.mp mem
    have hr := Nat.ordCompl_pos p mz
    have small : ordCompl[p] m<m := by
      refine lt_of_le_of_ne (Nat.ordCompl_le m p) ?_
      intro he
      exact Nat.not_dvd_ordCompl hp mz (he.symm ▸ dp)
    obtain ⟨s,hs,costS,full,supp⟩ := ih _ small hr
    have c := (hp.coprime_iff_not_dvd.mpr fun d => Nat.not_dvd_ordCompl hp mz (supp _ hp d)).symm
    have f := stabilize (ordCompl[p] m) s p (m.factorization p) (threshold m p) _ hp
      (hp.factorization_pos_of_dvd mz dp) hr hs ((Nat.coprime_ordCompl hp mz).symm.mul_left c)
      (Nat.le_pow_clog hp.one_lt _) le_rfl
    refine ⟨s*p^(threshold m p),Nat.mul_pos hs (Nat.pow_pos hp.pos),?_,?_,?_⟩
    · apply (Nat.mul_le_mul costS (threshold_cap mem)).trans
      rw [price,price,charge_step mem all]
      calc
        _ = (p^m.factorization p*ordCompl[p] m)^2*(m*charge (ordCompl[p] m)) := by ring
        _ ≤ _ := by rw [Nat.ordProj_mul_ordCompl_eq_self]
    · rw [Nat.mul_comm (ordCompl[p] m),Nat.ordProj_mul_ordCompl_eq_self,full,
        mul_left_comm,Nat.ordProj_mul_ordCompl_eq_self] at f
      exact f
    intro q pr dv
    rcases pr.dvd_mul.mp dv with u|u
    · exact (supp _ pr u).trans (Nat.ordCompl_dvd m p)
    exact (pr.dvd_of_dvd_pow u).trans dp

theorem ordered_set (hm:1<m) : ∃ n, 0<n ∧ n≤price m ∧ HasSet m n (2*m) := by
  obtain ⟨n,pos,le,h,_⟩ := ordered (show 0<m by omega)
  exact ⟨n,pos,le,h ▸ (tau_isGreatest hm pos).1⟩

#print axioms ordered_set
end Torus.Distribution
