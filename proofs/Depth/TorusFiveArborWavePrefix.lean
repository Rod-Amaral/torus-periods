import TorusFiveArborGlobeThird
namespace Torus.Pencil.Arbor.Depth.Wave
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Chain.Divide
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}

theorem supported (H:Feasible 3 (a+3) (a+3+(b+1)) z):3≤b:=by
  induction a generalizing z with
  | zero=>
    have J:=H.index_le (by decide:1<3)
    rw [Trio.three_cost] at J
    omega
  | succ a ih=>
    rw [show a+1+3+(b+1)=a+3+(b+1)+1 by omega] at H
    exact ih (H.restrict 0)

theorem fast_prefix (H:Feasible 3 (a+3) (a+3+(b+1)) z)
    (E:Account 3 (a+3) b 2 z C) (Q:¬Quiet 3 (a+3) z):Prefix 3 (a+3) (a+2) z:=by
  induction a generalizing z C with
  | zero=>
    have B:=supported H
    rw [show 0+3+(b+1)=b+4 by omega] at H
    exact (Globe.first H E Q B).1
  | succ a ih=>
    have D:¬Active (root 3 z):=(initial_prefix (by decide) H E).flat
    have L (i:F):¬Quiet 3 (a+3) (child z i):=row_live (by decide) H E (by decide) Q D i
    apply H.live_join D L
    intro i
    rw [show a+1+3+(b+1)=a+3+(b+1)+1 by omega] at H
    exact ih (H.restrict i) (E.descend H.lip (by omega) i) (L i)

theorem common (H:Feasible 3 (a+3) (a+3+(b+1)) z)
    (E:Account 3 (a+3) b 2 z C):Prefix 3 (a+3) (a+2) z:=by
  by_cases Q:Quiet 3 (a+3) z
  · apply Shortfall.plus (by decide) H _ Q
    intro U
    have :=limit H.lip E U
    omega
  exact fast_prefix H E Q

end Torus.Pencil.Arbor.Depth.Wave
