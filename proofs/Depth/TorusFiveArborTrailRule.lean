import TorusFiveArborTrailSplit
namespace Torus.Pencil.Arbor.Depth.Trail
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
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}
open Torus.Pencil.Arbor.Depth.Lens

open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.Reserve

theorem must_freeze (H:Feasible 3 (k+t+1) (2*(k+t+1)+c) z)
    (T:Tint 3 (k+t+1) t z f) (V:Binary (k+t+1) f A B)
    (N:A≠B) (J:2*c<t+min k 2):ConstantClass (k+t+1) t f:=by
  by_contra K
  exact J.not_ge (height H T V N (full_split H.lip T V N K))

theorem frozen (H:Feasible 3 m (2*m+c) z) (T:Tint 3 m t z f)
    (V:Binary m f A B) (N:A≠B) (L:t<m) (J:2*c<t+min (m-t-1) 2):
    ∃x:ℕ,x<3^m ∧ ∀y:ℕ,y<3^m→(3:ℤ)^t∣(y:ℤ)-x→(3:ℤ)^(t+1)∣z y-z x:=by
  obtain ⟨k,E⟩:=Nat.exists_eq_add_of_le' (show t+1≤m by omega)
  rw [←add_assoc] at E
  subst m
  obtain ⟨x,X,P⟩:=must_freeze H T V N (by omega)
  exact ⟨x,X,fun y Y K=>(T.diff X Y).mp (P y Y K).symm⟩

theorem frozen729 (H:Feasible 3 6 14 z) (T:Tint 3 6 t z f)
    (V:Binary 6 f A B) (N:A≠B) (L:3≤t) (U:t≤5):
    ∃x:ℕ,x<729 ∧ ∀y:ℕ,y<729→(3:ℤ)^t∣(y:ℤ)-x→(3:ℤ)^(t+1)∣z y-z x:=
  frozen (m:=6) (c:=2) H T V N (by omega) (by omega)

theorem final_level (H:Feasible 3 (t+1) (2*(t+1)+c) z)
    (T:Tint 3 (t+1) t z f) (V:Binary (t+1) f A B)
    (N:A≠B) (S:¬ConstantClass (t+1) t f):
    5*(t+1)≤2*(2*(t+1)+c)+1:=by
  by_contra! R
  apply S
  have K:=must_freeze (k:=0) (t:=t) (c:=c) (by simpa using H) (z:=z)
    (by simpa using T) (f:=f) (by simpa using V) N (by omega)
  simpa using K

end Torus.Pencil.Arbor.Depth.Trail
