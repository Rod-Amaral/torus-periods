import TorusFiveScaleFinal
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

def primesUp (p:ℕ) := (upto p).filter Nat.Prime
def smoothPart (m p:ℕ) := ∏ q∈primesUp p, q^(m.factorization q)
def charge (m:ℕ) := ∏ p∈m.primeFactors,smoothPart m p
def price (m:ℕ) := m^2*charge m

theorem up_iff : q∈primesUp p ↔ q.Prime ∧ q≤p := by
  rw [primesUp,mem_filter,mem_upto]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

theorem sm_pos (m p:ℕ) : 0<smoothPart m p :=
  prod_pos fun _ h => Nat.pow_pos (up_iff.mp h).1.pos

theorem sm_all (pos:0<m) (all:∀ q∈m.primeFactors,q≤p) :
    smoothPart m p=m := by
  have sub : m.primeFactors⊆primesUp p :=
    fun q h => up_iff.mpr ⟨(Nat.mem_primeFactors.mp h).1,all q h⟩
  apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization pos.ne').symm
  symm
  apply prod_subset sub
  intro q h no
  have nd : ¬q∣m := fun dv => no (Nat.mem_primeFactors.mpr ⟨(up_iff.mp h).1,dv,pos.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd nd,pow_zero]

theorem sm_mul (hm:0<m) (hn:0<n) (p:ℕ) :
    smoothPart (m*n) p=smoothPart m p*smoothPart n p := by
  simp only [smoothPart,Nat.factorization_mul hm.ne' hn.ne',add_apply,pow_add,prod_mul_distrib]

theorem charge_step (mem:p∈m.primeFactors) (all:∀ q∈m.primeFactors,q≤p) :
    charge m=m*charge (ordCompl[p] m) := by
  obtain ⟨hp,dv,mz⟩ := Nat.mem_primeFactors.mp mem
  have eq : (ordCompl[p] m).primeFactors=m.primeFactors.erase p := by
    ext q
    rw [mem_erase,Nat.mem_primeFactors,Nat.mem_primeFactors]
    constructor
    · rintro ⟨pr,d,_⟩
      exact ⟨fun e => Nat.not_dvd_ordCompl hp mz (e ▸ d),pr,d.trans (Nat.ordCompl_dvd m p),mz⟩
    rintro ⟨ne,pr,d,_⟩
    have H := Nat.ordProj_mul_ordCompl_eq_self m p
    have x := pr.dvd_mul.mp (H.symm ▸ d : q ∣ p^m.factorization p*ordCompl[p] m)
    exact ⟨pr,x.resolve_left fun z => ne ((Nat.prime_dvd_prime_iff_eq pr hp).mp
      (pr.dvd_of_dvd_pow z)),(Nat.ordCompl_pos p mz).ne'⟩
  rw [charge,charge,eq,←mul_prod_erase _ _ mem,sm_all (Nat.pos_of_ne_zero mz) all]
  congr 1
  apply prod_congr rfl
  intro q h
  obtain ⟨ne,d⟩ := mem_erase.mp h
  have lt := lt_of_le_of_ne (all q d) ne
  apply prod_congr rfl
  intro r hr
  have ne' := ((up_iff.mp hr).2.trans_lt lt).ne
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne ne']

#print axioms charge_step
end Torus.Distribution
