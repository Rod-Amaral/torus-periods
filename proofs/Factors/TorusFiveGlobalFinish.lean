import TorusFiveGlobalJoin
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}
variable {s w c m:ℕ} {X Y Z:ℤ}

variable {i v f:Tag q a p}

theorem combined (hq:q.Prime) (odd:2<q)
    (cop:Nat.Coprime q p) (cop₂:Nat.Coprime 2 p)
    (bound:2^(extent 0 k/2+1)≤q^l) (range:q^16≤2^(extent 0 k/2))
    (big:p≤2^t) (large:p≤q^(width 4 n))
    (iv:i≠v) (if':i≠f) (vf:v≠f)
    (H:Line (q^a) (q^(l+(3*a-2))) (marked l (extent 0 k/2) i) (marked l (extent 0 k/2) v) (marked l (extent 0 k/2) f))
    (O:Line p (p^(n+1+k+1)) (delivery t n k i) (delivery t n k v) (delivery t n k f)) : False := by
  apply encoded hq odd cop cop₂ bound range big large iv if' vf
  · obtain ⟨d,e,l,m,x,y,z,w⟩ := H
    simp only [Int.natCast_pow] at x y z w
    exact ⟨d*l,d*m,e*l,e*m,x.symm,y.symm,z.symm,w.symm,by ring⟩
  obtain ⟨d,e,l,m,x,y,z,w⟩ := O
  simp only [Int.natCast_pow] at y w
  exact ⟨d*l,d*m,e*l,e*m,x.symm,y.symm,z.symm,w.symm,by ring⟩

theorem construct (hq:q.Prime) (odd:2<q)
    (cop:Nat.Coprime q p) (cop₂:Nat.Coprime 2 p)
    (bound:2^(extent 0 k/2+1)≤q^l) (range:q^16≤2^(extent 0 k/2))
    (big:p≤2^t) (large:p≤q^(width 4 n)) :
    HasCap (q^a*p) (q^(l+(3*a-2))*p^(n+1+k+1)) (2*(q^a*p)) := by
  have base := cop.mul_right (cop.pow_right (n+1+k+1))
  have co : Nat.Coprime (q^a*q^(l+(3*a-2))) (p*p^(n+1+k+1)) := (base.pow_left _).mul_left (base.pow_left _)
  let e := (Fintype.equivFinOfCardEq (α:=Tag q a p) (n:=2*(q^a*p)) (by simp [Tag])).symm
  have take (i:Fin (2*(q^a*p))) := glue co (marked l (extent 0 k/2) (e i)) (delivery t n k (e i))
  choose f H using take
  refine ⟨f,?_⟩
  intro i j k' ij ik jk L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := H j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := H k'
  obtain ⟨A,B⟩ := (split co _ _ _).mp L
  exact combined hq odd cop cop₂ bound range big large (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
    (line_congr a₁ a₂ b₁ b₂ c₁ c₂ A) (line_congr a₃ a₄ b₃ b₄ c₃ c₄ B)


theorem attain (hq:q.Prime) (odd:2<q) (hp:0<p)
    (cop:Nat.Coprime q p) (cop₂:Nat.Coprime 2 p)
    (bound:2^(extent 0 k/2+1)≤q^l) (range:q^16≤2^(extent 0 k/2))
    (big:p≤2^t) (large:p≤q^(width 4 n)) :
    tau (q^a*p) (q^(l+(3*a-2))*p^(n+1+k+1))=2*(q^a*p) :=
  le_antisymm (tau_bound _ _) (le_tau (Nat.mul_pos (Nat.pow_pos hq.pos) hp)
    (construct hq odd cop cop₂ bound range big large))

#print axioms attain
end Torus.PairCode
