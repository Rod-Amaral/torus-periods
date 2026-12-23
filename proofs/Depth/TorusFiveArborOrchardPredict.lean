import TorusFiveArborOrchardMerge
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan

theorem unique_prediction (odd:2<p) (H:Feasible p (m+1) n z)
    (Q:n≤heightIndex p (m-t+1)+2*t) (T:Tint p (m+1) t z f)
    (J:b≤t) (L:t≤m) (Z:Predicted p (m-b+1) b f g):
    ∃A:F,Near p (m+1) f A ∧ ∀u<p^b,g u=A:=by
  have E:Barren p (t+1) t m n z:=no_pocket odd H L (by omega)
  have G:AllPairs p m t (t+1) z f:=
    fun _ _ _ _ _=>.inr (.inr ⟨by intro d T B;omega,by intro d T B;omega⟩)
  obtain ⟨s,R⟩:=Nat.exists_eq_add_of_le J
  obtain ⟨a,U⟩:=Nat.exists_eq_add_of_le (J.trans L)
  rw [add_comm] at R U
  subst m t
  rw [Nat.add_sub_cancel] at Z
  exact Z.merge odd G E T (by omega)

theorem prediction_cost (odd:2<p) (H:Feasible p (m+1) n z)
    (T:Tint p (m+1) t z f) (J:b≤t) (L:t≤m)
    (Z:Predicted p (m-b+1) b f g)
    (X:x<p^b) (Y:y<p^b) (N:g x≠g y):
    heightIndex p (m-t+1)+2*t+1≤n:=by
  by_contra! R
  obtain ⟨_,_,C⟩:=unique_prediction odd H (by omega) T J L Z
  exact N ((C x X).trans (C y Y).symm)

theorem predictions_three {f g:ℕ→ZMod 3} (H:Feasible 3 (m+1) (2*(m+1)+2) z)
    (T:Tint 3 (m+1) t z f) (J:b≤t) (L:t+3≤m)
    (V:∀u<3^b,6*groupSize 3 (m-b+1) (fun x=>f (u+3^b*x)) (g u)≥5*3^(m-b+1))
    (X:x<3^b) (Y:y<3^b):g x=g y:=by
  have W:=Torus.Pencil.Fuse.Arbor.ternaryLower (show 4≤m-t+1 by omega)
  have P:Predicted 3 (m-b+1) b f g:=by
    intro u U
    unfold Near
    have :=V u U
    omega
  obtain ⟨_,_,C⟩:=unique_prediction (by decide) H (by omega) T J (by omega) P
  exact (C x X).trans (C y Y).symm
end Torus.Pencil.Arbor.Depth
