import TorusFiveArborSectorPressure
namespace Torus.Pencil.Arbor.Depth.Sector
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}

theorem lit_height (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (L:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (G:Uniform k A t f) (V:Lit k A t f):
    2*t≤3*c:=by
  have M:Shield 3 (k+t+1) t (t+1) z f A:=by intro d J W;omega
  have O:OpenLevels 3 (k+t) t (t+1) z f A:=by intro d J W;omega
  obtain ⟨x,X,C⟩:=G.find
  have P:=price M O H T G V (Nat.lt_succ_self t) X C (k+c-1)
  have Q:=late_limit (b:=k+c-1) (D:=t+1) H (by omega) X
  have R:=P.trans (Nat.mul_le_mul_left 3 Q)
  rw [←mul_assoc 3] at R
  have :=Nat.le_of_mul_le_mul_right R (Nat.pow_pos (by decide:0<3))
  omega

theorem height (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (L:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (G:Uniform k A t f) (V:Binary (k+t+1) f A B) (N:A≠B):
    2*t≤3*c:=lit_height H L T G (G.lit V N)

theorem excludes729_five (H:Feasible 3 6 14 z)
    (T:Tint 3 6 5 z f) (G:Uniform 0 A 5 f) (V:Binary 6 f A B) (N:A≠B):False:=by
  have :=height (k:=0) (t:=5) (c:=2) H (by decide) T G V N
  omega

theorem excludes729_four (H:Feasible 3 6 14 z)
    (T:Tint 3 6 4 z f) (G:Uniform 1 A 4 f) (V:Binary 6 f A B) (N:A≠B):False:=by
  have :=height (k:=1) (t:=4) (c:=2) H (by decide) T G V N
  omega
end Torus.Pencil.Arbor.Depth.Sector
