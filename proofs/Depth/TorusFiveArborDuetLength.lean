import TorusFiveArborDuetPath
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth

theorem late_pair_limit (H:Feasible 3 (a+t+2) (2*(a+t+2)+c) z)
    (X:x<3^(a+t+2)) (Y:y<3^(a+t+2))
    (W:(4*(a+1)+2*j)*3^(a+t+1)≤
      late (a+t+2) (a+c) (t+1) z x+late (a+t+2) (a+c) (t+1) z y):
    j≤2*c+1:=by
  have K:=W.trans (Nat.add_le_add (late_limit (b:=a+c) (D:=t+1) H (by omega) X)
    (late_limit (b:=a+c) (D:=t+1) H (by omega) Y))
  rw [←add_mul] at K
  have :=Nat.le_of_mul_le_mul_right K (Nat.pow_pos (by decide:0<3))
  omega

theorem initial (H:Feasible 3 (a+t+2) (2*(a+t+2)+c) z)
    (Y:2*(a+2)+c≤heightIndex 3 (a+2))
    (T:Tint 3 (a+t+2) t z f) (G:Binary (a+t+2) f A B) (N:A≠B):
    Scene a t (t+1) (2*(a+t+2)+c) z f A B:=by
  refine ⟨?_,T,by omega,G,N,?_⟩
  · apply no_pocket (by decide) H (by omega)
    rw [show a+t+1-t+1=a+2 by omega]
    omega
  intro _ d J K
  omega

theorem agree_digit (T:Tint 3 m t z f) (A:F):PartialPrefix 3 m (t+1) z f A:=by
  intro x X U y Y V
  exact (T.diff X Y).mp (U.trans V.symm)

theorem depth_limit (H:Feasible 3 (a+t+2) (2*(a+t+2)+c) z)
    (Q:2*(a+1)+c≤heightIndex 3 (a+1)) (Y:2*(a+2)+c≤heightIndex 3 (a+2))
    (T:Tint 3 (a+t+2) t z f) (G:Binary (a+t+2) f A B) (V:A≠B)
    (J:j≤t) (U:7*high (a+t+2) t (t+1) z≤q)
    (M:3^j*q<groupSize 3 (a+t+2) f A) (N:3^j*q<groupSize 3 (a+t+2) f B)
    (small:6*(3^j*q)<3^(a+t+2)):
    j≤2*c+1:=by
  obtain ⟨x,X,y,Z,_,_,W⟩:=(initial H Y T G V).pair_load (by omega)
    (agree_digit T A) (agree_digit T B) J U M N small (a+c)
  exact late_pair_limit H X Z W
end Torus.Pencil.Arbor.Depth.Duet
