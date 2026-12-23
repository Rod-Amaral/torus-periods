import TorusFiveMixHeight
namespace Torus.Mix
open Ovals
variable {q a p r s b k i c j u v:ℕ}

theorem only_power (hr:r.Prime) (hp:p.Prime)
    (hd:s∈(period (r^c*p)).divisors) :
    ∃ j, ordCompl[p] s = r^j := by
  have ps := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (period_pos _)
  have ht := Nat.ordCompl_pos p ps.ne'
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd ht.ne' ?_⟩
  intro l hl d
  have t := prime_of_period hl ((d.trans (Nat.ordCompl_dvd s p)).trans (Nat.mem_divisors.mp hd).1)
  rcases hl.dvd_mul.mp t with h|h
  · exact (Nat.prime_dvd_prime_iff_eq hl hr).mp (hl.dvd_of_dvd_pow h)
  have eq := (Nat.prime_dvd_prime_iff_eq hl hp).mp h
  subst l
  exact False.elim (hp.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp ps.ne') d)

theorem more (hr:r.Prime) (hc:0<c) (hp:p.Prime) (range:Linear.Range r p)
    (eq:tau (r^c*p) (r^j*p)=r^c*(p+1))
    (two:2≤u) (size:u≤r^(Nat.clog r (p+1))) : Labels (r^c) (r^j) u := by
  apply (Tall.label_capacity hr hc two).mpr
  apply le_trans _ ((Linear.sharp hr hc hp range j).mp eq)
  exact Nat.add_le_add_left (Nat.sub_le_sub_right ((Nat.clog_le_iff_le_pow hr.one_lt).mpr size) 1) _

def TailBound (r c p q k:ℕ) :=
  ∀ j:ℕ, tau (r^c*p) (r^j*p) = r^c*(p+1) ∨ tau (r^c*p) (r^j*p) ≤ q^(k+1)

theorem one_short (hr:r.Prime) (hp:p.Prime) (pr:(r^c).Coprime p)
    (odd:2<p) (hc:0<c) (length:r^c*(p+1)≤q^(k+1)+1) : TailBound r c p q k := by
  intro j
  have co := pr.of_dvd_left (dvd_pow_self _ hc.ne')
  have := Extension.plane_bound hp (Nat.pow_pos hr.pos (n:=c)) (Nat.pow_pos hr.pos (n:=j))
    (pr.mul_left (co.pow_left j)) odd
  omega

#print axioms only_power
#print axioms more
end Torus.Mix
