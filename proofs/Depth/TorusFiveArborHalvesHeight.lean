import TorusFiveArborHalvesLift
namespace Torus.Pencil.Arbor.Depth.Halves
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

theorem Balanced.flip (G:Balanced k A t f) (V:Binary (k+t) f A B) (N:A≠B):
    Balanced k B t f:=by
  induction t generalizing f with
  | zero=>
    apply Balanced.leaf
    have :=V.total N
    have K:=G.count
    unfold Heavy Light at K ⊢
    omega
  | succ t ih=>
    apply Balanced.more
    · have :=V.total N
      have K:=G.count
      unfold Heavy Light at K ⊢
      omega
    exact fun i=>ih (G.down i) (V.down i)

theorem pressure_heavy (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z) (L:0<k+c)
    (T:Tint 3 (k+t+1) t z f) (G:Balanced k A (t+1) f)
    (V:Binary (k+t+1) f A B) (N:A≠B) (U:Heavy k (t+1) f A):
    t+1≤2*c+1:=by
  have M:Limit k t (t+1) z f A:=by intro d J W;omega
  obtain ⟨x,X,_,K⟩:=pressure M H T G V N (Nat.lt_succ_self t) U (k+c-1)
  have Q:=late_limit (b:=k+c-1) (D:=t+1) H (by omega) X
  have :=Nat.le_of_mul_le_mul_right (K.trans Q) (Nat.pow_pos (by decide:0<3))
  omega

theorem height (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z) (L:0<k+c)
    (T:Tint 3 (k+t+1) t z f) (G:Balanced k A (t+1) f)
    (V:Binary (k+t+1) f A B) (N:A≠B):
    t≤2*c:=by
  suffices E:t+1≤2*c+1 by omega
  rcases G.count with W|W
  · exact pressure_heavy H L T G V N W
  have K:=V.total N
  apply pressure_heavy H L T (G.flip V N) V.swap N.symm
  unfold Heavy
  unfold Light at W
  rw [←add_assoc k t 1] at W ⊢
  omega

theorem excludes729 (H:Feasible 3 6 14 z)
    (T:Tint 3 6 5 z f) (G:Balanced 0 A 6 f) (V:Binary 6 f A B) (N:A≠B):False:=by
  have :=height (k:=0) (t:=5) (c:=2) H (by decide) T G V N
  omega
end Torus.Pencil.Arbor.Depth.Halves
