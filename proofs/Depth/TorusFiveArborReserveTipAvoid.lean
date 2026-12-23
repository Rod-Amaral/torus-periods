import TorusFiveArborReserveTipLight
namespace Torus.Pencil.Arbor.Depth.Tip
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
open Torus.Pencil.Arbor.Depth.Reserve
variable {o h₀ j₀:ZMod 3}

variable {V:ℕ→ℤ}
theorem hit (H:Feasible 3 6 14 z) (N:Normal 3 (tip z i l o) V)
    (Q:∀r:F,r≠0→∃y<27,load 3 d r V y=9) (W:Prefix 3 3 d V) (X:x<27):
    ∀r:F,r≠0→ outside (d+3) r z i l o x=0:=by
  intro r R
  obtain ⟨y,Y,U⟩:=Q r R
  have B:(3:ℤ)^(d+3)∣tip z i l o y-tip z i l o x:=by
    rw [N.diff X Y,add_comm,pow_add]
    exact mul_dvd_mul_left _ (W _ X _ Y)
  rw [same_outside H.lip B]
  have C:=load_any (d:=d+3) (a:=5) H.free (put_lt i (put_lt l (put_lt o Y))) R
  rw [outside_eq H.lip,N.shift Y,U] at C
  omega

theorem avoid (H:Feasible 3 6 14 z) (K:Gain 3 3 (tip z i l o) f A) (S:Solid 3 3 f A)
    (X:x<27):Avoid z i l o x:=by
  have U:Feasible 3 3 11 (tip z i l o):=((H.restrict i).restrict l).restrict o
  obtain ⟨V,G,N⟩:=tip_normal U K S
  by_cases Q:Quiet 3 3 V
  · right
    apply hit (d:=1) H N _ _ X
    · intro r R
      have W:Feasible 3 3 (heightIndex 3 3) (Torus.Tree.cut 3 3 V):=by
        rw [Trio.three_cost]
        exact G.cut Q
      obtain ⟨y,Y,J⟩:=minimum_fill (by decide:0<2) W R
      refine ⟨y,Y,?_⟩
      rw [shift_load G.lip Q 0 r Y,J]
      rfl
    intro x X y Y
    exact Quiet.deep G.lip Q X Y (k:=0) (by simp)
  left
  exact hit (d:=0) H N (fun _ R=>full_sign G Q R) (by intro a _ b _;simp) X

end Torus.Pencil.Arbor.Depth.Tip
