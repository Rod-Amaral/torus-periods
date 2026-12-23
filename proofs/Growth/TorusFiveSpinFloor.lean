import TorusFiveSpinRaised
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Stack Torus.Strips Torus.Distribution
variable {c d q j n:ℕ}

theorem odd_first (hc:c.Prime) (odd:2<c) : firstFull c=c^2 := by
  let _:Fact c.Prime:=⟨hc⟩
  exact ((mandatory_prime hc odd).first hc.one_lt (Nat.pow_pos hc.pos)).mpr (prime_full odd)

def extra (c p:ℕ) := c^(Nat.clog c p+1)

theorem extra_le (hc:c.Prime) (h:c*p≤c^j) : extra c p ≤ c^j := by
  cases j
  · rw [pow_zero] at h
    exact False.elim ((Tree.prime p).one_lt.not_ge ((Nat.le_mul_of_pos_left p hc.pos).trans h))
  rename_i j
  rw [pow_succ',mul_le_mul_iff_right₀ hc.pos] at h
  exact Nat.pow_le_pow_right hc.pos (Nat.succ_le_succ ((Nat.clog_le_iff_le_pow hc.one_lt).mpr h))

theorem odd_cost (hc:c.Prime) (odd:2<c) (hq:q.Prime) (a:c<q) (b:q<p) (big:43≤q)
    (sz:threshold (2*c)≤p) (low:p<2*(c*q)) (hn:0<n)
    (h:tau (c*q*p) n=2*(c*q*p)) :
    ∃d:ℕ,0<d ∧ n=d*(q*p)^2 ∧ (c^2*q≤d ∨ (2*q≤p ∧ extra c p≤d)) := by
  obtain ⟨d,pos,rfl,x⟩:=cost_at hc hq b big hn h
  have t:c^2∣d:=(((Nat.coprime_primes hc Nat.prime_two).mpr odd.ne').pow_left 2).dvd_of_dvd_mul_left x
  refine ⟨d,pos,rfl,?_⟩
  rcases odd_raise hc odd hq a b big pos h sz low with u|u|⟨sm,l⟩
  · have co:=((Nat.coprime_primes hc hq).mpr a.ne).pow_left 2
    exact .inl (Nat.le_of_dvd pos (co.mul_dvd_of_dvd_of_dvd t u))
  · have co:=((Nat.coprime_primes hc (Tree.prime p)).mpr (a.trans b).ne).pow_left 2
    exact .inl ((Nat.mul_le_mul_left _ b.le).trans (Nat.le_of_dvd pos (co.mul_dvd_of_dvd_of_dvd t u)))
  exact .inr ⟨sm,(extra_le hc l).trans (Nat.le_of_dvd pos (Nat.ordProj_dvd d c))⟩

#print axioms odd_cost

end
end Torus.Mirror.Spin
