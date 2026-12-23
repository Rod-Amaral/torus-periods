import TorusFiveArborTrineFull
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

theorem price (H:Feasible 3 (t+1+(a+1)) (2*(t+1+(a+1))+c) z)
    (Q:2*(a+1)+c≤heightIndex 3 (a+1))
    (P:Prefix 3 (t+1+(a+1)) t z):
    (2*t+5)*high (t+1+(a+1)) t (t+1) z≤3*(5+2*c)*3^(t+1+(a+1)):=by
  let W := eligible 3 t (t+1+(a+1)) z
  have B : W ⊆ range (3^(t+1)) := filter_subset _ _
  have K : Torus.Chain.Canopy.Together 3 t z W := by
    intro x X y Y
    have L := Nat.pow_le_pow_right (by decide:0<3) (show t+1 ≤ t+1+(a+1) by omega)
    exact P _ ((mem_range.mp (B X)).trans_le L) _ ((mem_range.mp (B Y)).trans_le L)
  have V := tight (by decide) H Q B (fun _ X => (mem_filter.mp X).2) K (by omega)
  rw [Nat.add_sub_cancel_left,pow_one,show 3+(t+1)*(3-1)=2*t+5 by omega,
    show 3+2+c*(3-1)=5+2*c by omega] at V
  apply (Nat.mul_le_mul_left _ (high_tile a t z)).trans
  rw [←mul_assoc,pow_add 3 (t+1) (a+1),←mul_assoc (3*(5+2*c))]
  exact Nat.mul_le_mul_right _ (V.trans (le_of_eq (by ring)))

theorem begin_node (H:Feasible 3 (a+t+2) (2*(a+t+2)+c) z)
    (Q:2*(a+1)+c≤heightIndex 3 (a+1)) (Y:2*(a+2)+c≤heightIndex 3 (a+2))
    (T:Tint 3 (a+t+2) t z f):
    Node a t (t+1) c (2*(a+t+2)+c) z f:=by
  refine ⟨?_,T,by omega,?_,by omega,by omega⟩
  · apply no_pocket (by decide) H (by omega)
    rw [show a+t+1-t+1=a+2 by omega]
    omega
  intro _ d J K
  omega

theorem concentration (H:Feasible 3 (a+t+2) (2*(a+t+2)+c) z)
    (Q:2*(a+1)+c≤heightIndex 3 (a+1)) (Y:2*(a+2)+c≤heightIndex 3 (a+2))
    (P:Prefix 3 (a+t+2) t z) (T:Tint 3 (a+t+2) t z f):
    ∃A:F,(2*t+5)*away 3 (a+t+2) f A≤6*(5+2*c)*cost c^2*3^(a+t+2):=by
  obtain ⟨A,M⟩:=(begin_node H Q Y T).core (agree_digit T)
  have W:(2*t+5)*high (a+t+2) t (t+1) z≤3*(5+2*c)*3^(a+t+2):=by
    rw [show a+t+2=t+1+(a+1) by omega] at H P ⊢
    exact price H Q P
  refine ⟨A,(Nat.mul_le_mul_left _ M).trans ?_⟩
  rw [mul_left_comm,mul_left_comm (2*t+5) 2,mul_left_comm (2*t+5) (cost c)]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ W))).trans
    (le_of_eq (by ring))
end Torus.Pencil.Arbor.Depth.Trine
