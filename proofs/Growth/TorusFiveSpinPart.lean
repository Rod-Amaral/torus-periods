import TorusFiveSpinRequired
import TorusFiveChordJump
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Stack Torus.Strips Torus.Distribution
variable {c d q j n:ℕ}

theorem freepart (hc:c.Prime) (hq:q.Prime) (a:c<q) (b:q<p) (big:43≤q)
    (hd:0<d) (cop:d.Coprime (q*p)) (h:tau (c*q*p) (d*(q*p)^2)=2*(c*q*p)) :
    2*q≤p ∧ tau (q*c*p) (q^2*ordProj[c] d*p^2)=2*(q*c*p) := by
  have hp:=Tree.prime p
  have cq:=(Nat.coprime_primes hc hq).mpr a.ne
  have cp:=(Nat.coprime_primes hc hp).mpr (a.trans b).ne
  have qp:=(Nat.coprime_primes hq hp).mpr b.ne
  have pos:=Nat.mul_pos hq.pos hp.pos
  have ne:=hd.ne'
  rw [mul_assoc c q,mul_comm c (q*p),mul_comm d _] at h
  have peak:=full_dvd_width pos (Nat.mul_pos (Nat.pow_pos pos) hd) hc.pos h
  rw [strip _ _ _ pos (Nat.pow_pos pos) hd (cop.symm.mul_left (cop.symm.pow_left 2)),
    mul_pow] at peak
  let _:Fact q.Prime:=⟨hq⟩
  have rig:Rigid q (q^2) p:=rigid_prime big b
  refine ⟨((rig.maximum_iff hq.pos (Nat.pow_pos hq.pos) (by omega)
    (qp.mul_left (qp.pow_left 2))).mp peak).2,?_⟩
  have g : (q*p).Coprime (ordCompl[c] d) := cop.symm.of_dvd_right (Nat.ordCompl_dvd d c)
  have f:=Nat.coprime_ordCompl hc ne
  have t:=(g.mul_left f).mul_left ((g.pow_left 2).mul_left (f.pow_left (d.factorization c)))
  have l:=strip _ _ _ (Nat.mul_pos pos hc.pos) (Nat.mul_pos (Nat.pow_pos pos (n:=2))
    (Nat.ordProj_pos d c)) (Nat.ordCompl_pos c ne) t
  rw [mul_assoc ((q*p)^2),Nat.ordProj_mul_ordCompl_eq_self,h] at l
  rw [mul_pow,mul_right_comm q p c,mul_right_comm (q^2) (p^2)] at l
  exact l.symm

#print axioms freepart
end
end Torus.Mirror.Spin
