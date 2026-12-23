import TorusFiveArborAheadAll
namespace Torus.Near
open ArcGap Ovals Finset Tall Average
variable {q r p m n a b k j l d u v c:ℕ}

theorem power_space (hq:q.Prime) (wide:Enough (q^a) a p d) : Space (q^a) p d:=by
  intro r R H
  have E: r=q:=(Nat.prime_dvd_prime_iff_eq R hq).mp (R.dvd_of_dvd_pow H)
  subst r
  rwa [Nat.factorization_pow_self hq]

theorem power_required (hq:q.Prime) (ha:0<a) (hp:p.Prime) (lt:q<p)
    (large:7≤p) (few:d<2*q^a) (wide:Enough (q^a) a p d)
    (big:q^a*(p+1)≤tau (q^a*p) (q^k*p)+d) :
    (exactFormula (q^a)).factorization q + (Nat.clog q (p+1-d) - 1) ≤ k := by
  let _ : Fact q.Prime:=⟨hq⟩
  have T:=wide 0 ha
  rw [budget] at T
  have L:=Nat.le_mul_of_pos_left (loss d) (Nat.pow_pos hq.pos (n:=a))
  unfold loss at L T
  have E:d+3≤p+1:=by omega
  have X:=(Nat.coprime_primes hq hp).mpr lt.ne
  have Y:=(X.pow_left a).mul_left (X.pow_left k)
  have Z:=general_labels hp (Nat.pow_pos hq.pos (n:=k)) (power_space hq wide)
    (Y.mul_right Y) large few E big
  exact (label_capacity hq ha (by omega:2≤p+1-d)).mp Z

theorem power_jump (hq:q.Prime) (ha:0<a) (hp:p.Prime) (range:Linear.Range q p)
    (large:7≤p) (few:d<2*q^a) (wide:Enough (q^a) a p d)
    (gap:q^(Nat.clog q (p+1)-1)+d<p+1)
    (big:q^a*(p+1)≤tau (q^a*p) (q^k*p)+d) :
    tau (q^a*p) (q^k*p)=q^a*(p+1) := by
  have H:=power_required hq ha hp (Linear.smaller hq range) large few wide big
  have G : Nat.clog q (p+1)≤Nat.clog q (p+1-d) := by
    by_contra! e
    have := (Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1-d) (y:=Nat.clog q (p+1)-1)).mp (by omega)
    omega
  exact (Linear.sharp hq ha hp range k).mpr
    ((Nat.add_le_add_left (Nat.sub_le_sub_right G 1) _).trans H)
end Torus.Near
