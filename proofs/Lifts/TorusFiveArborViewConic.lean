import TorusFiveArborViewChoose
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Digit
open Torus.Decomposition
variable {F G B₀ B₁ X₀ Y₀:ℕ→ZMod p} {q:ZMod p} {P₀:Finset ℕ}

open Trine
variable {r₀ u₀ t₀ c₀ i₁ j₁ k₁:ZMod p} {ρ:ℕ≃ℕ}

noncomputable def forbidden (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):Finset (ZMod p):=
  insert 0 (univ.filter (external p a d z x))

theorem pair_board (E:∀t,external p a d z x t → t=q)
    (F:Finds (members p a d z x) (first p a) (last p a d z) q)
    (H:Feasible p (a+1) (a+1+(d+1)) z):∃B,Board p a d z x B:=by
  obtain ⟨i,I,j,J,U,V⟩:=F
  refine ⟨_,U,V,?_,?_⟩
  · intro s S l L m M N W
    rw [E _ S,ax_swap,ax_swap] at W
    rw [E _ S] at S
    exact clear_old H S _ (inside I J L) _ (inside I J M)
      (fun A=>N ((Equiv.swap i j).injective A)) W
  intro s S l L
  rw [E _ (outer_of_mem S),ax_swap]
  exact ⟨_,inside I J L,rfl⟩

theorem single (H:Feasible p (a+1) (a+1+(d+1)) z)
    (P:5<p) (M:p%3=2) (C:(members p a d z x).card≤3)
    (Q:external p a d z x q) (N:q≠0) (E:∀t,external p a d z x t → t=q):
    ∃B,Board p a d z x B:=by
  by_cases L:Spread (members p a d z x) (last p a d z)
  · exact ⟨_,untouched H L⟩
  exact pair_board E (choose_swap P M C distinct N (arcs_old H _) (clear_old H Q) L) H

def parabola (X₀:ℕ→ZMod p) (b:ZMod p) (i:ℕ):ZMod p:=X₀ i*(X₀ i+b)

theorem direction (L:X₀ x≠X₀ y) (A:axis X₀ (parabola X₀ c₀) q x=axis X₀ (parabola X₀ c₀) q y):
    X₀ x+X₀ y+c₀=q:=by
  rw [axis,axis,parabola,parabola] at A
  apply mul_left_cancel₀ (sub_ne_zero.mpr L)
  linear_combination A

theorem conic (E:Spread P₀ X₀) (c:ZMod p):Arcs P₀ X₀ (parabola X₀ c):=by
  intro i I j J k K L M N q A B
  have C:=direction (E _ I _ J L) A
  have D:=direction (E _ I _ K M) B
  apply E _ J _ K N
  linear_combination C-D

theorem missing {U:Finset (ZMod p)} (E:Spread P₀ X₀)
    (H:U.card*P₀.card.choose 2<p):
    ∃c:ZMod p,∀q∈U,Spread P₀ (axis X₀ (parabola X₀ c) q):=by
  let S:=(U ×ˢ P₀.powersetCard 2).image (fun b=>b.1-∑i∈b.2,X₀ i)
  have L:S.card<(univ:Finset (ZMod p)).card:=by
    simp only [card_univ,ZMod.card]
    refine lt_of_le_of_lt card_image_le ?_
    rwa [card_product,card_powersetCard]
  obtain ⟨c,_,K⟩:=exists_mem_notMem_of_card_lt_card L
  refine ⟨c,?_⟩
  intro q Q x X y Y N A
  have R:=direction (E _ X _ Y N) A
  have V:({x,y}:Finset ℕ)∈P₀.powersetCard 2:=by
    apply mem_powersetCard.mpr
    exact ⟨by intro i h;simp at h;grind,by simp [N]⟩
  apply K
  refine mem_image.mpr ⟨(q,{x,y}),mem_product.mpr ⟨Q,V⟩,?_⟩
  simp [N,←R]

end Digit

end View

end Switch

end Torus.Compression.Repair.Prune
