import TorusFiveArborOrbitRayForestProduct
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable [DecidableEq α] [Fintype α] [Fintype β]

theorem chance_single (x:β):chance (fun y=>y=x)=1/(Fintype.card β:ℚ):=by
  have E:event (fun y=>y=x)={x}:=by ext y;simp [member]
  rw [chance,E,card_singleton,Nat.cast_one]

variable [Nonempty β]

theorem chance_eq (x:α) (y:β):chance (fun f:α → β=>f x=y)=1/(Fintype.card β:ℚ):=
  (chance_point x (fun v=>v=y)).trans (chance_single _)

theorem chance_cond (P:(α → β) → Prop) (x:α) (C:ℚ)
    (Q:β → (α → β) → Prop) (H:∀f,P f → Q (f x) f)
    (A:∀y,Reads (Q y) ({x}ᶜ)) (L:∀y,chance (Q y)≤C):chance P≤C:=by
  let W:β → (α → β) → Prop:=fun y f=>f x=y ∧ Q y f
  have B (y:β):chance (W y)≤1/(Fintype.card β:ℚ)*C:=by
    have D:Disjoint ({x}:Set α) ({x}ᶜ):=disjoint_compl_right
    unfold W
    rw [(reads_at x (fun v=>v=y)).independent (A y) D,chance_eq]
    exact mul_le_mul_of_nonneg_left (L y) (by positivity)
  have J:chance P≤chance (fun f=>∃y∈univ,W y f):=
    chance_mono fun f E=>⟨f x,mem_univ _,rfl,H f E⟩
  apply (J.trans (chance_sum _ W)).trans
  apply (sum_le_sum (s:=univ) (fun y _=>B y)).trans
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc]
  have V:0<(Fintype.card β:ℚ):=by exact_mod_cast Fintype.card_pos
  rw [mul_one_div,div_self V.ne',one_mul]

theorem repeat_chance (P:β → Prop):
    chance (fun f:α → β=>∀x,P (f x))=(chance P)^(Fintype.card α):=by
  have D (x:α) (_:x∈(univ:Finset α)) (y:α) (_:y∈(univ:Finset α)) (E:x≠y):
      Disjoint ({x}:Set α) ({y}:Set α):=by simp [E]
  have B:=chance_all univ (fun x (f:α → β)=>P (f x)) (fun x=>{x}) (fun x _=>reads_at x P) D
  simpa only [mem_univ,forall_const,chance_point,prod_const,card_univ] using B

end
end Torus.Duplex.Forest
