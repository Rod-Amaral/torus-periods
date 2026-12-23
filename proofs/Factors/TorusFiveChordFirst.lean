import TorusFiveChordMain
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)
open Torus.Stack Torus.Strips Torus.Distribution
variable {a b c d r p q n:ℕ} {l:List ℕ}

theorem full_first (hc:1<c) : tau c (firstFull c)=2*c :=
  le_antisymm (tau_bound _ _) ((tau_isGreatest hc (first_pos _)).2 (first_least hc).1.2)

theorem minimum_in (hc:1<c) (hn:0<n) (eq:tau c n=2*c) :
    firstFull c≤Nat.gcd n (period c) := by
  rw [reduce_height _ _ hc hn] at eq
  have pos:=Nat.gcd_pos_of_pos_left (period c) hn
  exact (first_least hc).2 ⟨pos,eq ▸ (tau_isGreatest hc pos).1⟩

theorem period_co (co:c.Coprime d) : (period c).Coprime d := by
  apply Nat.coprime_of_dvd
  intro q hq hd
  exact hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (prime_of_period hq hd) co)

theorem multiply_first (hc:1<c) (hd:1<d) (co:c.Coprime d) :
    firstFull c*firstFull d ≤ firstFull (c*d) := by
  have h:=full_first (hc.trans_le (Nat.le_mul_of_pos_right _ (by omega:0<d)))
  have hp:=first_pos (c*d)
  have f:=minimum_in hc hp (full_dvd_width (by omega:0<c) hp (by omega:0<d) h)
  have h' : tau (d*c) (firstFull (c*d))=2*(d*c):=by rw [mul_comm d c];exact h
  have g:=minimum_in hd hp (full_dvd_width (by omega:0<d) hp (by omega:0<c) h')
  have cop:=(period_co (period_co co).symm).symm
  apply (Nat.mul_le_mul f g).trans
  exact Nat.le_of_dvd hp ((cop.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    ).mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))

theorem first_square (hc:1<c) (ord:Ordered l) (co:c.Coprime l.prod) :
    firstFull c*l.prod^2 ≤ firstFull (c*l.prod) := by
  by_cases e:1<l.prod
  · have q:=one.floor (by simp [Mandatory]) ord
    rw [one_mul,one_mul] at q
    exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd (first_pos _) (q _ (first_pos _) (full_first e)))
      ).trans (multiply_first hc e co)
  have := ord.pos
  simp [show l.prod=1 by omega]

#print axioms multiply_first
#print axioms first_square
end
end Torus.Chord
