import TorusFiveArborGridBoard
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

theorem Board.each (H:Board m z) (r:ZMod 3):∃i:ZMod 3,privateAt m (tilt (color m z) r) i:=by
  have B:=H.move r
  obtain ⟨x,X,V⟩:=guaranteed B.good B.flat
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  rw [←color_move]
  exact ⟨i,B.special U V⟩

theorem Board.every (H:Board m z) (Q:¬varied m (color m z) I) (r:ZMod 3):
    privateAt m (tilt (color m z) r) I:=by
  have B:=H.move r
  rw [←varied_move m (color m z) r I,←color_move] at Q
  rw [←color_move]
  have F:Feasible 3 (m+1) (m+2+(m+1)) (child (translate 3 (m+1) r z) I):=B.good.restrict I
  have V:¬live m (paint 3 m (child (translate 3 (m+1) r z) I)):=by
    rw [←branch_eq]
    rintro ⟨x,X,α,β,N⟩
    apply Q
    refine ⟨x,X,α,β,?_⟩
    simp only [branch,paint,slot_put] at N
    exact N
  obtain ⟨x,X,U⟩:=single_cut (by decide) F (B.flat.down B.good.lip I) V
    (fun _=>guaranteed)
  exact B.special X (U.up B.good.lip)

def wide (m:ℕ) (Y:ℕ→ZMod 3) (i:ZMod 3):Prop:=
  ∃u<3^(m+1),∃v<3^(m+1),Y (put i u)≠Y (put i v)

theorem Board.wide (H:Board m z) (i:ZMod 3):Grid.wide m (color m z) i:=by
  by_contra L
  have D (u) (U:u<3^(m+1)) (v) (V:v<3^(m+1)):color m z (put i u)=color m z (put i v):=
    Classical.byContradiction fun N=>L ⟨u,U,v,V,N⟩
  let j:=i+1
  let r:=color m z (put j 0)-color m z (put i 0)
  have B:¬varied m (color m z) i:=by
    rintro ⟨u,U,α,β,N⟩
    exact N (D _ (slot_lt U _) _ (slot_lt U _))
  obtain ⟨a,⟨u,U,T⟩,P⟩:=H.every B r
  apply P j (by simp [j]) 0 (by positivity)
  rw [←T]
  simp only [tilt,put_cast,D u U 0 (by positivity)]
  unfold r
  unfold j
  ring

def hole (m:ℕ) (Y:ℕ→ZMod 3) (i a:ZMod 3):Prop:=
  ∀u<3^(m+1),Y (put i u)≠a

theorem hole.eq (H:wide m Y I) (U:hole m Y I A) (V:hole m Y I B):A=B:=by
  obtain ⟨u,X,v,Z,N⟩:=H
  have E:∀a b x y:ZMod 3,¬(x≠y ∧ x≠a ∧ y≠a ∧ x≠b ∧ y≠b ∧ a≠b):=by decide
  exact Classical.byContradiction fun P=>E A B _ _ ⟨N,U u X,U v Z,V u X,V v Z,P⟩

theorem privateAt.holes (Q:privateAt m (tilt Y R) I):
    ∃a:ZMod 3,∀j:ZMod 3,j≠I → hole m Y j (a+R*j):=by
  obtain ⟨a,_,D⟩:=Q
  refine ⟨a,?_⟩
  intro j J u U E
  apply D j J u U
  rw [tilt,put_cast,E,add_sub_cancel_right]

end Grid

end Three

end Last

end Torus.Chain.Canopy
