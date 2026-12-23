import TorusFiveStackStep
namespace Torus.Stack
open Finset Strips
open scoped Classical
variable {a b c d m n p q : ℕ} {I : Type} [Fintype I] {f : I→Point}


variable [Fact p.Prime]

theorem test (ha:0<a) (co:a.Coprime p) (j:ℕ) :
    Amplifies a p 1 j ↔ (exactFormula (a*p)).factorization p ≤ j := by
  have hp:=Tree.prime p
  have big:= hp.one_lt.trans_le (Nat.le_mul_of_pos_left p ha)
  obtain ⟨per,least⟩:=formula_period _ big
  exact amplification_iff hp ha Nat.one_pos co (by rwa [pow_one])
    (by rw [pow_one];exact per.1 : IsPeriod _ (exactFormula (a*p)))
    (by rw [pow_one];exact least)

theorem lower (ha:0<a) (co:a.Coprime p) (odd:2<p) :
    2≤(exactFormula (a*p)).factorization p := by
  have hp:=Tree.prime p
  have size:1<a*p^1:=by rw [pow_one]; exact hp.one_lt.trans_le (Nat.le_mul_of_pos_left p ha)
  by_contra! e
  have h:=((test ha co 1).mpr (by omega)).up hp ha Nat.one_pos
    (by rwa [mul_one]) size (le_refl 1)
  rw [pow_one,one_mul,one_column ha,transpose_tau (Nat.mul_pos ha hp.pos) hp.pos,
    mul_comm a p,strip _ _ _ hp.pos hp.pos ha (co.symm.mul_left co.symm),plane p hp odd] at h
  omega

theorem upper (ha:0<a) (co:a.Coprime p) (odd:2<p) {j:ℕ} (size:2*a≤p^(j+1)) :
    (exactFormula (a*p)).factorization p ≤ 2+j :=
  (test ha co _).mp (transfer_amplifies (Tree.prime p) Nat.one_pos ha co size
    (by rw [pow_one];exact prime_full odd))

theorem Rigid.transition (s:Rigid a b p) (ha:0<a) (hb:0<b) (odd:2<p) (co:(a*b).Coprime p)
    (peak:tau a b=2*a) :
    (exactFormula (a*p)).factorization p = 2 ↔ 2*a≤p := by
  have hp:=Tree.prime p
  have c:=co.of_dvd_left (dvd_mul_right a b)
  constructor
  · intro e
    have size:1<a*p^1:=by rw [pow_one];exact hp.one_lt.trans_le (Nat.le_mul_of_pos_left p ha)
    have h:=((test ha c 2).mpr e.le).up hp ha hb co size (le_refl 2)
    rw [pow_one,peak] at h
    exact ((s.maximum_iff ha hb odd co).mp (h.trans (by ring))).2
  exact fun size=> le_antisymm (upper ha c odd (j:=0) (by rwa [zero_add,pow_one]))
    (lower ha c odd)

theorem Rigid.exact (s:Rigid a b p) (ha:0<a) (hb:0<b) (odd:2<p) (co:(a*b).Coprime p)
    (peak:tau a b=2*a) (room:2*a≤p^2) :
    (exactFormula (a*p)).factorization p = if 2*a≤p then 2 else 3 := by
  split
  · exact (s.transition ha hb odd co peak).mpr ‹_›
  have c:=co.of_dvd_left (dvd_mul_right a b)
  have := upper ha c odd (j:=1) room
  have := lower ha c odd
  have bad:=s.transition ha hb odd co peak
  omega

#print axioms Rigid.transition
#print axioms Rigid.exact
end Torus.Stack
