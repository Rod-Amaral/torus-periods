import TorusFiveArborWeftLine
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

def height (a:ℕ):ℕ:=(a+1)*(2*(a+1))+(a+1)

theorem conflict (X:x<3^(a+1)) (Y:y<3^(a+1)) (U:u<3^(a+1)) (N:x≠y)
    (G:g<2*(a+1)) (Q:(2:ℤ)^(g+1)∣(y:ℤ)-x) (V:Exact 2 g ((u:ℤ)-x))
    (L:Line (3^(a+1)) (3^height a) (pt 3 (code a) x) (pt 3 (code a) y) (pt 3 (code a) u)):
    False:=by
  apply different X Y N
  apply parallel (d:=a+(a+1)*g+1) L
  · have :=Nat.mul_le_mul_left (a+1) G
    rw [Nat.succ_eq_add_one,mul_add,mul_one] at this
    unfold height
    omega
  · dsimp only [pt]
    rw [←mul_sub,show a+(a+1)*g+1+(a+1)=a+(a+1)*g+(a+1)+1 by omega,pow_succ']
    exact mul_dvd_mul_left _ (closer X Y Q)
  have E:=code_exact X U G V
  dsimp only [pt]
  rw [←mul_sub,Exact,pow_succ' _ (a+(a+1)*g+1),pow_succ' _ (a+(a+1)*g)]
  refine ⟨mul_dvd_mul_left _ E.1,?_⟩
  intro T
  apply E.2
  rw [pow_succ']
  exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp T

theorem feasible (a:ℕ):Feasible 3 (a+1) (height a) (code a):=by
  refine ⟨code_lip a,?_⟩
  intro x X y Y u U N M K L
  obtain ⟨g,G,V⟩:=bit_index X Y N
  obtain ⟨j,J,W⟩:=bit_index X U M
  rcases lt_trichotomy g j with H|rfl|H
  · exact conflict X U Y M G ((pow_dvd_pow _ H).trans W.1) V (reversed_line L)
  · have Z:Exact 2 g ((x:ℤ)-y):=by
      rw [←neg_sub,Exact,dvd_neg,dvd_neg]
      exact V
    exact conflict Y U X K G (by rw [←sub_sub_sub_cancel_right (u:ℤ) (y:ℤ) (x:ℤ)];exact third_bit V W)
      Z (turned_line L)
  exact conflict X Y U N J ((pow_dvd_pow _ H).trans V.1) W L
end Torus.Pencil.Stagger
