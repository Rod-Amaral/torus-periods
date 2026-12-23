import TorusFiveArborWeftTail
namespace Torus.Pencil.Stagger
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b g x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {r:ZMod 3}

theorem low_waste (X:x<3^(a+1)) (W:(a+1)*(2*(a+1))≤b+1):
    waste 3 (a+1) b (code a) x<5*3^a:=by
  have K (w:ℕ×F) (C:w∈Allowed 3 (b+1)):
      load (a+1) w.1 w.2 (code a) x+gap (a+1) w.1 w.2 (code a) x≤ceiling a w.1 w.2:=by
    obtain ⟨d,r⟩:=w
    apply upper X
    rcases (allowed_iff.mp C).2 with P|P
    · exact .inl P
    exact .inr (by dsimp;omega)
  have V:=(sum_le_sum K).trans_lt ((cover_sum a b).trans_lt (strict_budget a))
  rw [sum_add_distrib,←waste,add_mul (2*(a+1)) 5] at V
  have U:=atom_total (code_lip a) a b x
  rw [show (a+1)*(3-1)=2*(a+1) by omega] at U
  omega

theorem all_orders (a:ℕ):
    ∃b:ℕ,∃z:ℕ→ℤ,Feasible 3 (a+1) (a+1+(b+1)) z ∧
      ∀x<3^(a+1),waste 3 (a+1) b z x<5*3^a:=by
  let b:=(a+1)*(2*(a+1))-1
  have J:0<(a+1)*(2*(a+1)):=by positivity
  have K:b+1=(a+1)*(2*(a+1)):=by unfold b;omega
  refine ⟨b,code a,?_,fun _ X=>low_waste X K.ge⟩
  rw [K,add_comm (a+1) ((a+1)*(2*(a+1)))]
  exact feasible a
end Torus.Pencil.Stagger
