import TorusFiveMixUpper
namespace Torus.Mix
variable {q a p r s b k i c j u v:ℕ}

theorem mixed_exact (hq:q.Prime) (ha:0<a) (hp:p.Prime) (hr:r.Prime) (hc:0<c)
    (qr:(r^c*p).Coprime q) (pr:(r^c).Coprime p)
    (large:2*(r^c*q^a)<p) (range:Linear.Range r p) (other:Linear.Range q p)
    (count:2*r^c≤q^(k+1)) (check:TailBound r c p q k)
    (cnt:u+v=p+1) (right:u+v*q^a≤r^(Nat.clog r (p+1))) (left:u*r^c+v≤q^(k+1))
    (small:q^k<p+1) :
    (exactFormula (r^c*q^a*p)).factorization q =
      (exactFormula (q^a)).factorization q+k := by
  apply le_antisymm (mixed_upper hq ha hp hr hc qr pr large range count check cnt right left)
  apply le_trans _ (Extension.lower hq ha hp (Nat.pow_pos hr.pos) qr pr other large)
  have := Nat.le_pow_clog hq.one_lt (p+1)
  have s : k<Nat.clog q (p+1) := by
    by_contra! e
    exact small.not_ge (this.trans (Nat.pow_le_pow_right hq.pos e))
  omega

theorem one_less (hq:q.Prime) (ha:0<a) (hp:p.Prime) (hr:r.Prime) (hc:0<c)
    (qr:(r^c*p).Coprime q) (pr:(r^c).Coprime p)
    (large:2*(r^c*q^a)<p) (range:Linear.Range r p) (other:Linear.Range q p)
    (edge:r^c*(p+1)=q^(k+1)+1) (room:p+q^a≤r^(Nat.clog r (p+1)))
    (small:q^k<p+1) :
    (exactFormula (r^c*q^a*p)).factorization q =
      (exactFormula (q^a)).factorization q+k := by
  have two := Nat.one_lt_pow hc.ne' hr.one_lt
  have odd:2<p := (Nat.mul_le_mul_left 2 (show 1≤r^c*q^a from Nat.mul_pos
    (Nat.pow_pos hr.pos) (Nat.pow_pos hq.pos))).trans_lt large
  have check := one_short hr hp pr odd hc edge.le
  rw [mul_add,mul_one,mul_comm (r^c) p] at edge
  apply mixed_exact (u:=p) (v:=1) hq ha hp hr hc qr pr large range other _ check rfl
    (by simpa using room) (by omega) small
  have g := Nat.mul_le_mul_right (r^c) (show 2≤p by omega)
  omega

#print axioms mixed_exact
#print axioms one_less
end Torus.Mix
