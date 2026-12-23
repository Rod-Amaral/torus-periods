import TorusFiveTritTriple
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w : ℕ} {u b c:ℤ}

theorem ternary_construct (ha:0<a) :
    HasCap (2^a*3) (2^(2*a-1)*27) (2*(2^a*3)) := by
  have base : Nat.Coprime 2 (3*27):=by decide
  have co : Nat.Coprime (2^a*2^(2*a-1)) (3*27) := (base.pow_left _).mul_left (base.pow_left _)
  let e := (Fintype.equivFinOfCardEq (α:=Group a 3) (n:=2*(2^a*3)) (by simp [Group])).symm
  have take (i:Fin (2*(2^a*3))) := glue co (binary 2 (e i)) (ternary (e i))
  choose f H using take
  refine ⟨f,?_⟩
  intro i j k ij ik jk L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := H j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := H k
  obtain ⟨A,B⟩ := (split co _ _ _).mp L
  exact trit_clear ha (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
    (line_congr a₁ a₂ b₁ b₂ c₁ c₂ A) (line_congr a₃ a₄ b₃ b₄ c₃ c₄ B)

theorem ternary_full (ha:0<a) :
    tau (2^a*3) (2^(2*a-1)*27)=2*(2^a*3) :=
  le_antisymm (tau_bound _ _) (le_tau (by positivity) (ternary_construct ha))

theorem ternary_threshold (ha:0<a) (hn:0<n) (dv:27∣n) :
    HasSet (2^a*3) n (2*(2^a*3)) ↔ 2^(2*a-1)∣n :=
  reaches ha (by decide) hn (by decide:0<27) (ternary_full ha) (by decide) dv

#print axioms ternary_construct
#print axioms ternary_threshold
end Torus.Interleave
