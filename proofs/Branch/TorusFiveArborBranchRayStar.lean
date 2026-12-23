import TorusFiveArborBranchRayLeaning
namespace Torus.Pencil.Arbor.Depth.BranchRay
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
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy

theorem enough (g:F→ℕ) (O:Odd m) (H:3*m+s≤2*(g 0+g 1+g 2)):
    (∃o e:F,e≠o ∧ m<2*g o ∧ m<2*g e) ∨ ∃h:F,m+s<2*g h:=by
  obtain ⟨v,V⟩:=O
  by_contra! R
  have :=R.2 0
  have :=R.2 1
  have :=R.2 2
  have :=R.1 0 1 (by decide)
  have :=R.1 0 2 (by decide)
  have :=R.1 1 2 (by decide)
  omega

theorem upper_grand
    (V:3^(k+t+2)+3^k≤2*groupSize 3 (k+t+2) (f ∘ put l) A):
    (∃o e:F,e≠o ∧ 3^(k+t+1)<2*weight (k+t+1) f A l o ∧
      3^(k+t+1)<2*weight (k+t+1) f A l e) ∨
      ∃h:F,3^(k+t+1)+3^k<2*weight (k+t+1) f A l h:=by
  apply enough (weight (k+t+1) f A l) ((by decide:Odd (3:ℕ)).pow)
  rw [sizes,sum3,pow_succ' 3 (k+t+1)] at V
  exact V

theorem Leaning.star (G:Leaning k A (t+2) f):Star (k+t+1) f A:=by
  obtain ⟨l,V⟩:=G.2
  refine ⟨l,?_⟩
  intro i _
  have K:3^k<3^(k+t+1):=Nat.pow_lt_pow_right (by decide) (by omega)
  have :=Nat.pow_pos (by decide:0<3) (n:=k)
  rcases upper_grand (k:=k) (t:=t) (l:=l) (A:=A) (f:=f) V with ⟨o,e,N,U,U'⟩|⟨h,Q⟩
  · left
    obtain ⟨h,Q⟩:=(G.down i).2
    change 3^(k+t+1)+3^k≤2*weight (k+t+1) f A i h at Q
    exact ⟨h,o,e,N,by omega,by omega,by omega,by omega,by omega⟩
  right
  have L (o:F):3^(k+t+1)≤2*weight (k+t+1) f A i o+3^k:=((G.down i).down o).lower
  have :=L 0
  have :=L 1
  exact ⟨h,0,1,by decide,by omega,by omega,by omega,by omega,by omega⟩
end Torus.Pencil.Arbor.Depth.BranchRay
