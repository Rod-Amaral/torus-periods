import TorusFiveArborOrbitRayForestLocal
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {S T:Set α} {P Q:(α → β) → Prop}

theorem reads_at (x:α) (P:β → Prop):Reads (fun f=>P (f x)) {x}:=by
  intro f g E
  change P (f x) ↔ P (g x)
  rw [E x rfl]


variable [DecidableEq α] [Fintype α] [Fintype β] [Nonempty β]

theorem chance_all (U:Finset ι) (W:ι → (α → β) → Prop) (V:ι → Set α)
    (H:∀i∈U,Reads (W i) (V i)) (D:∀i∈U,∀j∈U,i≠j → Disjoint (V i) (V j)):
    chance (fun f=>∀i∈U,W i f)=∏i∈U,chance (W i):=by
  induction U using Finset.induction_on with
  | empty=>simpa using chance_true (α → β)
  | @insert i U I ih=>
    have H₀:∀j∈U,Reads (W j) (V j):=fun j J=>H j (mem_insert_of_mem J)
    have D₀:∀a∈U,∀b∈U,a≠b → Disjoint (V a) (V b):=
      fun a A b B=>D a (mem_insert_of_mem A) b (mem_insert_of_mem B)
    have L:Disjoint (V i) {x|∃j∈U,x∈V j}:=by
      apply Set.disjoint_left.mpr
      rintro x X ⟨j,J,Y⟩
      exact Set.disjoint_left.mp (D _ (mem_insert_self _ _) _ (mem_insert_of_mem J)
        (fun E=>I (E.symm ▸ J))) X Y
    simp only [forall_mem_insert,prod_insert I]
    rw [(H _ (mem_insert_self _ _)).independent (Reads.all H₀) L,ih H₀ D₀]

def turn (x:α) (p:(α → β)×β):(α → β)×β:=
  (Function.update p.1 x p.2,p.1 x)

omit [Fintype α] [Fintype β] [Nonempty β] in
theorem turn_twice (x:α) (p:(α → β)×β):turn x (turn x p)=p:=by
  simp [turn]

theorem chance_point (x:α) (P:β → Prop):chance (fun f:α → β=>P (f x))=chance P:=by
  have E:(event (fun f:α → β=>P (f x)) ×ˢ (univ:Finset β)).card=
      ((univ:Finset (α → β)) ×ˢ event P).card:=by
    refine card_bij' (fun p _=>turn x p) (fun p _=>turn x p) ?_ ?_
      (fun p _=>turn_twice _ _) (fun p _=>turn_twice _ _)
    · intro p I
      have Y:=member.mp (mem_product.mp I).1
      exact mem_product.mpr ⟨mem_univ _,member.mpr Y⟩
    intro p I
    refine mem_product.mpr ⟨member.mpr ?_,mem_univ _⟩
    simpa only [turn,Function.update_self] using member.mp (mem_product.mp I).2
  rw [card_product,card_product,card_univ,card_univ,mul_comm (Fintype.card (α → β))] at E
  have L:0<(Fintype.card (α → β):ℚ):=by exact_mod_cast Fintype.card_pos
  have M:0<(Fintype.card β:ℚ):=by exact_mod_cast Fintype.card_pos
  exact (div_eq_div_iff L.ne' M.ne').mpr (by exact_mod_cast E)

end
end Torus.Duplex.Forest
