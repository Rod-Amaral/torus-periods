import TorusFiveTwinTranslate
namespace Torus.Mirror
open Finset
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (S : Scene q p)

theorem Scene.centered :
    ∃ A B C D k : Q, A≠0 ∧ k≠0 ∧ ∀ i x,
    S.Y (S.g i) x=A*x^2+B*x+C+(D-k*i) ∧
    S.Y (1-S.g i) x=A*x^2+B*x+C-(D-k*i) := by
  obtain ⟨k,kn,a⟩ := S.translate false
  obtain ⟨l,_,b⟩ := S.translate true
  change ∀ i x:Q, S.Y (S.g i) x=S.base false x+k*(x-i) at a
  change ∀ i x:Q, S.Y (1-S.g i) x=S.base true x+l*(x-i) at b
  rw [S.equal_slope a b] at b
  obtain ⟨A,B,C,an,g⟩ := S.quad_base false
  obtain ⟨j,hj⟩ := S.onto (mirror_good (S.ok 0) true)
  change S.g j=1-S.g 0 at hj
  have two := RowGraph.two_ne (p:=q) (by have := S.big; omega)
  have cut : k*j/2*2=k*j := div_mul_cancel₀ _ two
  refine ⟨A,B+k,C-k*j/2,k*j/2,k,an,kn,?_⟩
  intro i x
  constructor
  · linear_combination a i x+g x
  have v := b 0 x
  rw [←hj] at v
  linear_combination b i x + a j x + g x - v + cut

#print axioms Scene.centered
end Torus.Mirror
