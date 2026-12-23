import TorusFiveArborBranchRayCover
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

theorem finish (M:OpenLevels 3 k 0 D z f A) (H:Feasible 3 (k+1) n z)
    (T:Tint 3 (k+1) 0 z f) (G:Cover k A 0 f)
    (X:x<3^k) (C:f (put i x)=A):DeepAt 3 0 k D (child z i) x:=by
  cases k with
  | zero=>
    intro u U _ v V _ _ _
    have E:u=v:=by rw [pow_zero] at U V;omega
    rw [E,sub_self];exact dvd_zero _
  | succ k=>
    obtain ⟨y,Y,N⟩:=G.other
    have V:=M
    subst A
    exact (at_child (a:=0) H.lip i).mp (finish_levels (by decide)
      (H.raise_height (Nat.le_succ n)) T (put_lt i X) Y (Ne.symm N) V)

theorem base_child (M:OpenLevels 3 k 0 D z f A) (H:Feasible 3 (k+1) n z)
    (T:Tint 3 (k+1) 0 z f) (G:Cover k A 0 f) (i:F):
    PartialPrefix 3 k D (child z i) (f ∘ put i) A:=by
  intro x X C y Y _
  have K:=finish M H T G (i:=i) X C _ X (Nat.ModEq.refl _) _ Y 0 (by decide) (by simp)
  rwa [zero_add] at K



theorem bottom (M:Sector.Shield 3 (k+1) 0 D z f A) (O:OpenLevels 3 k 0 D z f A)
    (H:Feasible 3 (k+1) n z) (T:Tint 3 (k+1) 0 z f) (G:Cover k A 0 f)
    (J:0<D):Gain (k+1) D z f A:=by
  refine ⟨Sector.assemble M H.lip T ?_ (base_child O H T G) J,?_⟩
  · intro i x X C
    rw [Sector.solid T H.lip X C]
    have :=Nat.pow_pos (by decide:0<3) (n:=k)
    omega
  intro i
  exact of_deep (Lip.sub H.lip i) (fun _ X C=>finish O H T G X C)

theorem compose (M:Rich (k+t+2) (t+1) D z f A)
    (H:Lip 3 z) (T:Tint 3 (k+t+2) (t+1) z f)
    (J:t+1<D) (G:Cover k A (t+1) f)
    (Z:∀l:F,Gain (k+t+1) D (child z l) (f ∘ put l) A):
    Gain (k+t+2) D z f A:=by
  refine ⟨?_,Z⟩
  have P (l:F):=(Z l).share
  by_cases L:0<t
  · obtain ⟨l,Q⟩:=G.2.2 L
    obtain ⟨y,Y,E⟩:=(G.down l).find
    exact stitch M H T P Q Y E J
  have E:t=0:=by omega
  subst t
  exact lift_nine M H T P G.2.1 J
end Torus.Pencil.Arbor.Depth.BranchRay
