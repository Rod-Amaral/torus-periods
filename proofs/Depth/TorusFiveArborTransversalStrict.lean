import TorusFiveArborTransversalLate
namespace Torus.Pencil.Arbor.Depth.Transversal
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
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Shear

theorem strict_uniform (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (L:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (G:Uniform k A t f) (V:Lit k A t f):
    2*t<3*c:=by
  have M:Sector.Shield 3 (k+t+1) t (t+1) z f A:=by intro d J W;omega
  have O:OpenLevels 3 (k+t) t (t+1) z f A:=by intro d J W;omega
  obtain ⟨x,X,C⟩:=G.find
  obtain ⟨y,Y,E,Q⟩:=late_strict (b:=k+c-1) (D:=t+1) H (by omega) X
  have U:f y=A:=((T.diff X Y).mpr E).symm.trans C
  have P:=Sector.price M O H T G V (Nat.lt_succ_self t) Y U (k+c-1)
  have R:=P.trans_lt (Nat.mul_lt_mul_of_pos_left Q (by decide:0<3))
  rw [←mul_assoc 3] at R
  have :=Nat.lt_of_mul_lt_mul_right R
  omega

theorem strict_binary (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (L:0<k+c) (T:Tint 3 (k+t+1) t z f)
    (G:Uniform k A t f) (V:Binary (k+t+1) f A B) (N:A≠B):
    2*t<3*c:=strict_uniform H L T G (G.lit V N)

theorem excludes729_three (H:Feasible 3 6 14 z)
    (T:Tint 3 6 3 z f) (G:Uniform 2 A 3 f) (V:Binary 6 f A B) (N:A≠B):False:=by
  have :=strict_binary (k:=2) (t:=3) (c:=2) H (by decide) T G V N
  omega
end Torus.Pencil.Arbor.Depth.Transversal
