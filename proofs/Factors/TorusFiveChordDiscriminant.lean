import TorusFiveChordSparse
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {S:Finset (ZMod p)} {Q:ZMod p→Polynomial (ZMod p)} {u d:ℕ}

def discriminant (A B E t:F) : P :=
  quadratic (t-B-2*A*t) ((t-B)^2-4*A*E-(t-B-2*A*t)^2)

theorem disc_eval (A B E t x:F) :
    eval x (discriminant A B E t)=(t+x-B)^2-4*A*(t*x+E) := by
  simp only [discriminant,quadratic,eval_add,eval_pow,eval_X,eval_C]
  ring

theorem disc_copies (A B E t:F) (S:Finset F) :
    (S.filter (fun v=>discriminant A B E v=discriminant A B E t)).card≤2 := by
  have sub:S.filter (fun v=>discriminant A B E v=discriminant A B E t)⊆{t,2*B-t}:=by
    intro v h
    have e:=congrArg (eval (0:F)) (mem_filter.mp h).2
    rw [disc_eval,disc_eval] at e
    have z:(v-t)*(v-(2*B-t))=0:=by linear_combination e
    simp only [mem_insert,mem_singleton]
    exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp
  exact (card_le_card sub).trans (card_le_two)

theorem disc_family (A B E:F) (hp:2<p) (big:2≤S.card)
    (miss:∀t∈S,∀x∈S,t≠x→ ¬IsSquare ((t+x-B)^2-4*A*(t*x+E))) :
    Family S (discriminant A B E) := by
  refine ⟨fun _ _=>quad_degree _ _,fun _ _=>quad_monic _ _,?_,
    fun _ _=>disc_copies _ _ _ _ _,?_⟩
  · intro t ht
    apply quad_free hp
    intro e
    obtain ⟨x,hx,n⟩:=exists_mem_ne (by omega:1<S.card) t
    apply miss t ht x hx (Ne.symm n)
    rw [←disc_eval,discriminant,e,quadratic,map_zero,add_zero,eval_pow]
    exact IsSquare.sq _
  intro t ht x hx n
  rw [disc_eval]
  exact miss t ht x hx n

#print axioms disc_family
end
end Torus.Chord
