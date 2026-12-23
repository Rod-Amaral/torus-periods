import TorusFiveMixMore
namespace Torus.Mix
open Ovals
variable {q a p r s b k i c j u v:ℕ}

theorem mixed_upper (hq:q.Prime) (ha:0<a) (hp:p.Prime) (hr:r.Prime) (hc:0<c)
    (qr:(r^c*p).Coprime q) (pr:(r^c).Coprime p)
    (large:2*(r^c*q^a)<p) (range:Linear.Range r p)
    (count:2*r^c≤q^(k+1)) (check:TailBound r c p q k)
    (cnt:u+v=p+1) (right:u+v*q^a≤r^(Nat.clog r (p+1))) (left:u*r^c+v≤q^(k+1)) :
    (exactFormula (r^c*q^a*p)).factorization q ≤
      (exactFormula (q^a)).factorization q+k := by
  have pos := Nat.pow_pos hr.pos (n:=c)
  have both := Nat.mul_pos pos hp.pos
  have hm := (Nat.one_lt_pow ha.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_left _ both)
  rw [mul_right_comm (r^c) (q^a)]
  obtain ⟨le,small⟩ := formula_period _ hm
  apply (amplification_iff hq both ha qr hm le.1 small).mp
  intro s hd
  have ps := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (period_pos _)
  have cq := divisor_coprime hq qr hd
  let t := ordCompl[p] s
  have ht : 0 < t := Nat.ordCompl_pos p ps.ne'
  have ct := cq.of_dvd_left (Nat.mul_dvd_mul_left (r^c*p) (Nat.ordCompl_dvd s p))
  have cp := pr.mul_left (Nat.coprime_ordCompl hp ps.ne').symm
  have eq : t * p^(s.factorization p) = s := Nat.div_mul_cancel (Nat.ordProj_dvd s p)
  have g := lift_height hq ha hp pos ht ct cp large count
    (b:=(exactFormula (q^a)).factorization q)
  suffices cover : tau (r^c*p) (t*p) ≤ q^(k+1) ∨ ∃ u v:ℕ, u+v=p+1 ∧ u*r^c+v≤q^(k+1) ∧
      tau (r^c*p) (t*p) = r^c*(p+1) ∧ Labels (r^c) t (u+v*q^a) by
    have ans := g cover ((power_full_iff hq ha).mpr le_rfl) (s.factorization p)
    rwa [eq] at ans
  obtain ⟨j,e⟩ := only_power hr hp hd
  change t=r^j at e
  rw [e]
  rcases check j with x|x
  · have l := Nat.le_mul_of_pos_right v (Nat.pow_pos hq.pos (n:=a))
    exact Or.inr ⟨u,v,cnt,left,x,more hr hc hp range x (by omega) right⟩
  exact Or.inl x

#print axioms mixed_upper
end Torus.Mix
