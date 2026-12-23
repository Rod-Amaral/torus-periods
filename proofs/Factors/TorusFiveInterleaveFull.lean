import TorusFiveInterleaveProof
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n : ℕ}

theorem construct (hp:p.Prime) (odd:2<p) (ha:0<a) (large:p≤2^t) :
    HasCap (2^a*p) (2^(2*a-1)*p^(t+2)) (2*(2^a*p)) := by
  have cop := (Nat.coprime_primes Nat.prime_two hp).mpr odd.ne
  have base := cop.mul_right (cop.pow_right (t+2))
  have co : Nat.Coprime (2^a*2^(2*a-1)) (p*p^(t+2)) := (base.pow_left _).mul_left (base.pow_left _)
  let e := (Fintype.equivFinOfCardEq (α:=Group a p) (n:=2*(2^a*p)) (by simp [Group])).symm
  have take (i:Fin (2*(2^a*p))) := glue co (binary t (e i)) (primePart t (e i))
  choose f H using take
  refine ⟨f,?_⟩
  intro i j k ij ik jk L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := H j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := H k
  obtain ⟨A,B⟩ := (split co _ _ _).mp L
  exact clear hp ha large (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
    (line_congr a₁ a₂ b₁ b₂ c₁ c₂ A) (line_congr a₃ a₄ b₃ b₄ c₃ c₄ B)

theorem full (hp:p.Prime) (odd:2<p) (ha:0<a) :
    tau (2^a*p) (2^(2*a-1)*p^(Nat.clog 2 p+2)) = 2*(2^a*p) :=
  le_antisymm (tau_bound _ _) (le_tau (Nat.mul_pos (by positivity) hp.pos)
    (construct hp odd ha (Nat.le_pow_clog (by decide) _)))

theorem unbounded_saving (hp:p.Prime) (odd:2<p) (k:ℕ) :
    ∃ B, ∀ a:ℕ, B≤a →
      tau (2^a*p) (2^(2*a-1)*p^(Nat.clog 2 p+2))=2*(2^a*p) ∧
      p^(Nat.clog 2 p+1+k) < 2*2^a := by
  refine ⟨p^(Nat.clog 2 p+1+k)+1,?_⟩
  intro a ha
  have u := Nat.lt_two_pow_self (n:=a)
  exact ⟨full hp odd (by omega),by omega⟩

#print axioms full
#print axioms unbounded_saving
end Torus.Interleave
