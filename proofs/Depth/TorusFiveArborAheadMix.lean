import TorusFiveMixExact
import TorusFiveArborAheadJump
namespace Torus.Near
open ArcGap Ovals Finset Tall Average
variable {q r p m n a b k j l d u v c:ℕ}

theorem power_tail (hr:r.Prime) (hc:0<c) (hp:p.Prime) (range:Linear.Range r p)
    (large:7≤p) (few:d<2*r^c) (wide:Enough (r^c) c p d)
    (gap:r^(Nat.clog r (p+1)-1)+d<p+1)
    (price:r^c*(p+1)≤q^(k+1)+d+1) : Mix.TailBound r c p q k := by
  intro j
  by_cases b : r^c*(p+1)≤tau (r^c*p) (r^j*p)+d
  · exact Or.inl (power_jump hr hc hp range large few wide gap b)
  exact Or.inr (by omega)

theorem power_mix (hq:q.Prime) (ha:0<a) (hp:p.Prime) (hr:r.Prime) (hc:0<c)
    (qr:(r^c*p).Coprime q) (pr:(r^c).Coprime p)
    (large:2*(r^c*q^a)<p) (range:Linear.Range r p) (other:Linear.Range q p)
    (seven:7≤p) (few:d<2*r^c) (wide:Enough (r^c) c p d)
    (gap:r^(Nat.clog r (p+1)-1)+d<p+1)
    (price:r^c*(p+1)≤q^(k+1)+d+1)
    (cnt:u+v=p+1) (right:u+v*q^a≤r^(Nat.clog r (p+1))) (left:u*r^c+v≤q^(k+1))
    (small:q^k<p+1) :
    (exactFormula (r^c*q^a*p)).factorization q =
      (exactFormula (q^a)).factorization q+k := by
  have E:=power_tail hr hc hp range seven few wide gap price
  have F:2*r^c≤q^(k+1):=by
    have X:=Nat.mul_le_mul_right (r^c) seven
    rw [mul_add,mul_one,mul_comm (r^c) p] at price
    have T:=Nat.pow_pos hr.pos (n:=c)
    omega
  exact Mix.mixed_exact hq ha hp hr hc qr pr large range other F E cnt right left small
end Torus.Near
