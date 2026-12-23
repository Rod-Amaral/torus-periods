import TorusFiveArborOrbitRayCircle
namespace Torus.Duplex.Circle
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {n m k i j l a b:ℕ}


theorem shifted_flip (N:3≤n) (I:i<2*n) (J:j<2*n) (E:i≠j)
    (H:(i+j)%(2*n)=2*n-2 ∨ (i+j)%(2*n)=2*n-4):
    shade n ((i+2)%(2*n))≠shade n ((j+2)%(2*n)):=by
  apply shade_flip (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  right
  refine ⟨?_,?_⟩
  · have :=short_mod I (by omega:2<2*n)
    have :=short_mod J (by omega:2<2*n)
    omega
  rw [Nat.mod_add_mod,Nat.add_mod_mod,show i+2+(j+2)=i+j+4 by omega,←Nat.mod_add_mod]
  have :=short_mod (Nat.mod_lt (i+j) (show 0<2*n by omega)) (by omega:4<2*n)
  have U:=Nat.mod_lt ((i+j)%(2*n)+4) (show 0<2*n by omega)
  omega

def odd_frame (N:3≤n) (O:n%2=1):Frame n where
  large:=by omega
  a:=2*n-2
  b:=2*n-4
  paint:=fun i=>shade n ((i+2)%(2*n))
  distinct:=by omega
  shape:=by intro u H;omega
  anti:=fun i _=>shifted_anti (by omega) i 2
  flip:=fun _ _ I J E H=>shifted_flip N I J E H

end
end Torus.Duplex.Circle
