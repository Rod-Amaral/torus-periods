import TorusFiveJointClear
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

theorem build (hq:q.Prime) (odd:2<q) (ha:0<a)
    (cop:Nat.Coprime q p) (size:q≤2^t) (large:p≤q^(width 4 n)) :
    HasCap (q^a*p) (q^(3*a-1)*p^(2*t*4+n+1)) (2*(q^a*p)) := by
  have base := cop.mul_right (cop.pow_right (2*t*4+n+1))
  have co : Nat.Coprime (q^a*q^(3*a-1)) (p*p^(2*t*4+n+1)) := (base.pow_left _).mul_left (base.pow_left _)
  let e := (Fintype.equivFinOfCardEq (α:=Tag q a p) (n:=2*(q^a*p)) (by simp [Tag])).symm
  have take (i:Fin (2*(q^a*p))) := glue co (flag (e i)) (track t n (e i))
  choose f H using take
  refine ⟨f,?_⟩
  intro i j k ij ik jk L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := H j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := H k
  obtain ⟨A,B⟩ := (split co _ _ _).mp L
  exact clear hq odd ha cop size large (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
    (line_congr a₁ a₂ b₁ b₂ c₁ c₂ A) (line_congr a₃ a₄ b₃ b₄ c₃ c₄ B)


theorem full (hq:q.Prime) (odd:2<q) (ha:0<a) (hp:0<p)
    (cop:Nat.Coprime q p) (size:q≤2^t) (large:p≤q^(width 4 n)) :
    tau (q^a*p) (q^(3*a-1)*p^(2*t*4+n+1))=2*(q^a*p) :=
  le_antisymm (tau_bound _ _) (le_tau (Nat.mul_pos (Nat.pow_pos hq.pos) hp)
    (build hq odd ha cop size large))

theorem enough (hq:q.Prime) (odd:2<q) (ha:0<a) (hp:0<p)
    (cop:Nat.Coprime q p) (size:q≤2^t) (large:p≤q^(width 4 n))
    (hm:0<m) (dv:q^(3*a-1)∣m) (dp:p^(2*t*4+n+1)∣m) :
    HasSet (q^a*p) m (2*(q^a*p)) := by
  have high := (Nat.one_lt_pow ha.ne' hq.one_lt).trans_le (Nat.le_mul_of_pos_right _ hp)
  have both := ((cop.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd dv dp
  have le := mono_height high (Nat.mul_pos (Nat.pow_pos hq.pos) (Nat.pow_pos hp)) both
  rw [full hq odd ha hp cop size large] at le
  have v := le_antisymm (tau_bound (q^a*p) m) le
  exact v ▸ (tau_isGreatest high hm).1

#print axioms build
#print axioms full
#print axioms enough
end Torus.PairCode
