import TorusFiveSpinRange
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Stack Torus.Strips Torus.Distribution
variable {c d q j n:ℕ}

theorem small_power (hc:c.Prime) (b:q<p) (a:c*p≤ordProj[c] d) (hd:0<d)
    (lt:d<c^2*q) : ordProj[c] d=extra c p := by
  apply le_antisymm _ (extra_le hc a)
  have s:d.factorization c≤Nat.clog c p+1:=by
    by_contra! h
    have e:=Nat.pow_le_pow_right hc.pos (show Nat.clog c p+2≤d.factorization c by omega)
    rw [add_comm,pow_add] at e
    have j:=Nat.mul_le_mul_left (c^2) (b.le.trans (Nat.le_pow_clog hc.one_lt p))
    have L:=Nat.le_of_dvd hd (Nat.ordProj_dvd d c)
    exact lt.not_ge (j.trans (e.trans L))
  exact Nat.pow_le_pow_right hc.pos s

theorem small_full (hc:c.Prime) (odd:2<c) (hq:q.Prime) (a:c<q) (b:q<p) (big:43≤q)
    (sz:threshold (2*c)≤p) (low:p<2*(c*q)) (hn:0<n)
    (h:tau (c*q*p) n=2*(c*q*p)) (lt:n<c^2*q*(q*p)^2) :
    2*q≤p ∧ extra c p<c^2*q ∧ tau (c*q*p) (extra c p*(q*p)^2)=2*(c*q*p) := by
  obtain ⟨d,pos,rfl,x⟩:=cost_at hc hq b big hn h
  have t:c^2∣d:=(((Nat.coprime_primes hc Nat.prime_two).mpr odd.ne').pow_left 2).dvd_of_dvd_mul_left x
  have u:=lt_of_mul_lt_mul_right lt (Nat.zero_le _)
  have nq:¬q∣d:=by
    intro w
    have co:=((Nat.coprime_primes hc hq).mpr a.ne).pow_left 2
    exact u.not_ge (Nat.le_of_dvd pos (co.mul_dvd_of_dvd_of_dvd t w))
  have np:¬p∣d:=by
    intro w
    have co:=((Nat.coprime_primes hc (Tree.prime p)).mpr (a.trans b).ne).pow_left 2
    exact u.not_ge ((Nat.mul_le_mul_left _ b.le).trans (Nat.le_of_dvd pos (co.mul_dvd_of_dvd_of_dvd t w)))
  have co:=(hq.coprime_iff_not_dvd.mpr nq).symm.mul_right ((Tree.prime p).coprime_iff_not_dvd.mpr np).symm
  have g:=((odd_raise hc odd hq a b big pos h sz low).resolve_left nq).resolve_left np
  have w:=small_power hc b g.2 pos u
  refine ⟨g.1,by rw [←w];exact (Nat.le_of_dvd pos (Nat.ordProj_dvd d c)).trans_lt u,?_⟩
  have m:=(freepart hc hq a b big pos co h).2
  rw [mul_comm q c,w,mul_comm (q^2),mul_assoc (extra c p),←mul_pow] at m
  exact m

#print axioms small_full

end
end Torus.Mirror.Spin
