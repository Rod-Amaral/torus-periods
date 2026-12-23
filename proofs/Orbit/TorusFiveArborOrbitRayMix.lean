import TorusFiveArborOrbitRayAll

/- Adapted from TorusFiveArborAheadJump, TorusFiveArborAheadMix for arbitrary maximal conics. -/
namespace Torus.Near
open ArcGap Ovals Finset Tall Average
variable {q r p m n a b k j l d u v c:ℕ}

theorem cover_power_required (hq:q.Prime) (ha:0<a) (hp:p.Prime) (lt:q<p)
    (large:7≤p) (few:ArcRoom (q^a) p d) (wide:Enough (q^a) a p d)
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
  have Z:=cover_general_labels hp (Nat.pow_pos hq.pos (n:=k)) (power_space hq wide)
    (Y.mul_right Y) large few E big
  exact (label_capacity hq ha (by omega:2≤p+1-d)).mp Z

theorem cover_power_jump (hq:q.Prime) (ha:0<a) (hp:p.Prime) (range:Linear.Range q p)
    (large:7≤p) (few:ArcRoom (q^a) p d) (wide:Enough (q^a) a p d)
    (gap:q^(Nat.clog q (p+1)-1)+d<p+1)
    (big:q^a*(p+1)≤tau (q^a*p) (q^k*p)+d) :
    tau (q^a*p) (q^k*p)=q^a*(p+1) := by
  have H:=cover_power_required hq ha hp (Linear.smaller hq range) large few wide big
  have G : Nat.clog q (p+1)≤Nat.clog q (p+1-d) := by
    by_contra! e
    have := (Nat.clog_le_iff_le_pow hq.one_lt (x:=p+1-d) (y:=Nat.clog q (p+1)-1)).mp (by omega)
    omega
  exact (Linear.sharp hq ha hp range k).mpr
    ((Nat.add_le_add_left (Nat.sub_le_sub_right G 1) _).trans H)
end Torus.Near

namespace Torus.Near
open ArcGap Ovals Finset Tall Average
variable {q r p m n a b k j l d u v c:ℕ}

theorem cover_power_tail (hr:r.Prime) (hc:0<c) (hp:p.Prime) (range:Linear.Range r p)
    (large:7≤p) (few:ArcRoom (r^c) p d) (wide:Enough (r^c) c p d)
    (gap:r^(Nat.clog r (p+1)-1)+d<p+1)
    (price:r^c*(p+1)≤q^(k+1)+d+1) : Mix.TailBound r c p q k := by
  intro j
  by_cases b : r^c*(p+1)≤tau (r^c*p) (r^j*p)+d
  · exact Or.inl (cover_power_jump hr hc hp range large few wide gap b)
  exact Or.inr (by omega)

theorem cover_power_mix (hq:q.Prime) (ha:0<a) (hp:p.Prime) (hr:r.Prime) (hc:0<c)
    (qr:(r^c*p).Coprime q) (pr:(r^c).Coprime p)
    (large:2*(r^c*q^a)<p) (range:Linear.Range r p) (other:Linear.Range q p)
    (seven:7≤p) (few:ArcRoom (r^c) p d) (wide:Enough (r^c) c p d)
    (gap:r^(Nat.clog r (p+1)-1)+d<p+1)
    (price:r^c*(p+1)≤q^(k+1)+d+1)
    (cnt:u+v=p+1) (right:u+v*q^a≤r^(Nat.clog r (p+1))) (left:u*r^c+v≤q^(k+1))
    (small:q^k<p+1) :
    (exactFormula (r^c*q^a*p)).factorization q =
      (exactFormula (q^a)).factorization q+k := by
  have E:=cover_power_tail hr hc hp range seven few wide gap price
  have F:2*r^c≤q^(k+1):=by
    have X:=Nat.mul_le_mul_right (r^c) seven
    rw [mul_add,mul_one,mul_comm (r^c) p] at price
    have T:2≤r^c:=hr.two_le.trans (Nat.le_self_pow hc.ne' _)
    have Y:=Nat.mul_le_mul_left p T
    omega
  exact Mix.mixed_exact hq ha hp hr hc qr pr large range other F E cnt right left small
end Torus.Near
