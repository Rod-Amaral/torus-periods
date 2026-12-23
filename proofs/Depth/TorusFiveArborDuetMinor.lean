import TorusFiveArborDuetShare
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth

theorem price_minor (H:Feasible 3 (a+t+2) (2*(a+t+2)+c) z)
    (Q:2*(a+1)+c≤heightIndex 3 (a+1)) (Y:2*(a+2)+c≤heightIndex 3 (a+2))
    (T:Tint 3 (a+t+2) t z f) (G:Binary (a+t+2) f A B) (V:A≠B)
    (J:2*c+2≤t):
    min (groupSize 3 (a+t+2) f A) (groupSize 3 (a+t+2) f B)≤
      21*3^(2*c+2)*high (a+t+2) t (t+1) z:=by
  by_contra! R
  let q:=7*high (a+t+2) t (t+1) z
  have E:21*3^(2*c+2)*high (a+t+2) t (t+1) z=3*(3^(2*c+2)*q):=by unfold q;ring
  have K:=G.total V
  rw [E] at R
  have W:=depth_limit H Q Y T G V J (le_refl q) (by omega) (by omega) (by omega)
  omega

theorem minority (H:Feasible 3 (a+t+2) (2*(a+t+2)+c) z)
    (Q:2*(a+1)+c≤heightIndex 3 (a+1)) (Y:2*(a+2)+c≤heightIndex 3 (a+2))
    (T:Tint 3 (a+t+2) t z f) (G:Binary (a+t+2) f A B) (V:A≠B):
    (2*t+5)*min (groupSize 3 (a+t+2) f A) (groupSize 3 (a+t+2) f B)≤
      42*3^(2*c+2)*(5+2*c)*3^(a+t+2):=by
  by_cases J:2*c+2≤t
  · have K:=price_minor H Q Y T G V J
    have L:(2*t+5)*high (a+t+2) t (t+1) z≤2*(5+2*c)*3^(a+t+2):=by
      rw [show a+t+2=t+1+(a+1) by omega] at H T G ⊢
      exact high_share H Q T G V
    apply (Nat.mul_le_mul_left _ K).trans
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ L).trans (le_of_eq (by ring))
  have Z:2*t+5≤42*3^(2*c+2)*(5+2*c):=by
    have P:1≤3^(2*c+2):=Nat.pow_pos (by decide)
    apply le_trans _ (Nat.mul_le_mul_right (5+2*c) (Nat.mul_le_mul_left 42 P))
    omega
  exact Nat.mul_le_mul Z ((min_le_left _ _).trans group_le)

theorem ternary_minority (H:Feasible 3 (a+t+2) (2*(a+t+2)+2) z)
    (Q:4≤a+1)
    (T:Tint 3 (a+t+2) t z f) (G:Binary (a+t+2) f A B) (V:A≠B):
    (2*t+5)*min (groupSize 3 (a+t+2) f A) (groupSize 3 (a+t+2) f B)≤
      275562*3^(a+t+2):=by
  exact minority H (Torus.Pencil.Fuse.Arbor.ternaryLower Q)
    (Torus.Pencil.Fuse.Arbor.ternaryLower (by omega)) T G V
end Torus.Pencil.Arbor.Depth.Duet
