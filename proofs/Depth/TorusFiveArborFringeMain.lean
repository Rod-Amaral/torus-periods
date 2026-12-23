import TorusFiveArborFringeThree
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Fringe
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}


theorem initial (S:Large a K c) (J:0<a)
    (H:Feasible 3 (a+t+2) (2*(a+t+2)+c) z) (T:Tint 3 (a+t+2) t z f):
    Stage a (t+1) c t z f:=by
  refine ⟨?_,T,fun _ d L I=>by omega,by omega,J,S.bound _ S.ks le_rfl⟩
  rwa [show 2*(a+1)+c+(t+1)+1+t=2*(a+t+2)+c by omega]

theorem spread (S:Large a K c) (J:0<a)
    (H:Feasible 3 (a+t+2) (2*(a+t+2)+c) z) (P:Prefix 3 (a+t+2) t z)
    (R:U⊆range (3^t)) (V:∀u∈U,splitAt 3 (a+t+2) t z u):9*U.card≤7*3^t:=by
  obtain ⟨f,T⟩:=P.tint
  exact (Nat.mul_le_mul_left 9 (measure H.lip T R V)).trans
    (three S (initial S J H T) (joined_first T))

theorem fewer (S:Large a K c) (J:0<a)
    (H:Feasible 3 (a+t+2) (2*(a+t+2)+c) z) (T:Tint 3 (a+t+2) t z f)
    (N:∀x<3^(a+t+2),f x≠C)
    (R:U⊆range (3^t)) (V:∀u∈U,splitAt 3 (a+t+2) t z u):9*U.card≤5*3^t:=by
  apply (Nat.mul_le_mul_left 9 (measure H.lip T R V)).trans
  apply two (C:=C) S (initial S J H T) (joined_first T)
  rintro ⟨x,X,Y,_⟩
  exact N _ X Y

theorem long_suffix (J:2324522933≤a+1):
    Large a 4 2:=by
  refine ⟨by decide,by omega,fun _ L _=>Torus.Pencil.Fuse.Arbor.ternaryLower L,?_⟩
  norm_num
  omega

theorem seven_ninths (J:2324522933≤a+1)
    (H:Feasible 3 (a+t+2) (2*(a+t+2)+2) z) (P:Prefix 3 (a+t+2) t z):
    9*#((range (3^t)).filter (splitAt 3 (a+t+2) t z))≤7*3^t:=
  spread (long_suffix J) (by omega) H P (filter_subset _ _) (fun _ L=>(mem_filter.mp L).2)

end Torus.Pencil.Arbor.Depth.Fringe
