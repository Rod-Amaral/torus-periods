import TorusFiveArborOrbitRayForest
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

def Reads (P:(α → β) → Prop) (S:Set α):Prop:=
  ∀f g,(∀x∈S,f x=g x) → (P f ↔ P g)

variable {S T:Set α} {P Q:(α → β) → Prop}

theorem Reads.mono (H:Reads P S) (L:S⊆T):Reads P T:=
  fun f g E=>H f g (fun x X=>E x (L X))

theorem Reads.negate (H:Reads P S):Reads (fun f=>¬P f) S:=
  fun f g E=>not_congr (H f g E)

theorem Reads.and' (H:Reads P S) (J:Reads Q S):Reads (fun f=>P f ∧ Q f) S:=
  fun f g E=>and_congr (H f g E) (J f g E)

theorem Reads.all {U:Finset ι} {W:ι → (α → β) → Prop} {V:ι → Set α}
    (H:∀i∈U,Reads (W i) (V i)):
    Reads (fun f=>∀i∈U,W i f) {x|∃i∈U,x∈V i}:=by
  intro f g E
  exact forall_congr' (fun i=>forall_congr' (fun I=>H i I _ _ (fun x X=>E _ ⟨i,I,X⟩)))

def mix (S:Set α) (f g:α → β) (x:α):β:=if x∈S then f x else g x

def swap (S:Set α) (p:(α → β)×(α → β)):(α → β)×(α → β):=
  (mix S p.1 p.2,mix S p.2 p.1)

theorem swap_twice (S:Set α) (p:(α → β)×(α → β)):swap S (swap S p)=p:=by
  apply Prod.ext <;> funext x <;> by_cases X:x∈S <;> simp [swap,mix,X]

theorem Reads.left (H:Reads P S) (f g:α → β):P (mix S f g) ↔ P f:=
  H _ _ (fun _ X=>ite_eq_left X)

theorem Reads.right (H:Reads Q T) (D:Disjoint S T) (f g:α → β):Q (mix S f g) ↔ Q g:=
  H _ _ (fun _ X=>ite_eq_right (fun L=>Set.disjoint_left.mp D L X))

variable [DecidableEq α] [Fintype α] [Fintype β]

theorem Reads.independent (H:Reads P S) (J:Reads Q T) (D:Disjoint S T):
    chance (fun f=>P f ∧ Q f)=chance P*chance Q:=by
  have E:(event (fun f=>P f ∧ Q f) ×ˢ (univ:Finset (α → β))).card=
      (event P ×ˢ event Q).card:=by
    refine card_bij' (fun p _=>swap S p) (fun p _=>swap S p) ?_ ?_
      (fun p _=>swap_twice _ _) (fun p _=>swap_twice _ _)
    · intro p I
      obtain ⟨X,Y⟩:=member.mp (mem_product.mp I).1
      exact mem_product.mpr ⟨member.mpr ((H.left _ _).mpr X),member.mpr ((J.right D _ _).mpr Y)⟩
    intro p I
    obtain ⟨X,Y⟩:=mem_product.mp I
    exact mem_product.mpr ⟨member.mpr ⟨(H.left _ _).mpr (member.mp X),
      (J.right D _ _).mpr (member.mp Y)⟩,mem_univ _⟩
  rw [card_product,card_product,card_univ] at E
  by_cases L:0<Fintype.card (α → β)
  · have V:(Fintype.card (α → β):ℚ)≠0:=by positivity
    unfold chance
    field_simp
    exact_mod_cast E
  simp [chance,Nat.eq_zero_of_not_pos L]

end
end Torus.Duplex.Forest
