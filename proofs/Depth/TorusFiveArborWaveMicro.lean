import TorusFiveArborWaveTrack
namespace Torus.Pencil.Arbor.Depth.Wave
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}

structure Micro (b:ℕ) (z:ℕ→ℤ) (C:Policy 3) : Prop where
  height:Feasible 3 3 (b+4) z
  alive:¬Quiet 3 3 z
  valid:Account 3 3 b 2 z C
  bound:∀x<27,(∑w∈Allowed 3 (b+1),C x w.1 w.2)≤70
  level:3≤b
  six:C 0 1 1=6 ∧ C 0 1 2=6
  five:C 0 2 1=5 ∧ C 0 2 2=5

theorem micro (H:Feasible 3 3 (3+(b+1)) z) (Q:¬Quiet 3 3 z)
    (D:∀x<27,waste 3 3 b z x≤16):Micro b z (minimumPolicy 3 3 z):=by
  have B:=supported (a:=0) H
  have E:Account 3 3 b 2 z (minimumPolicy 3 3 z):=minimum_valid (a:=2) H
    (fun x X=>(D x X).trans (by decide))
  have J:Feasible 3 3 (b+4) z:=by rwa [show b+4=3+(b+1) by omega]
  have K:∀x<27,(∑w∈Allowed 3 (b+1),minimumPolicy 3 3 z x w.1 w.2)≤70:=by
    intro x X
    exact (totals (a:=2) (x:=x) H).trans (by have W:=D x X;norm_num only;omega)
  exact ⟨J,Q,E,K,B,⟨(clear H Q D one_ne_zero).1,(clear H Q D (by decide)).1⟩,
    equal_five J E Q B K⟩

theorem Micro.row (G:Micro b z C) (i:F):∃s:Fin 12,panel z C 1 i=saved (minor s):=by
  obtain ⟨s,S,J⟩:=classify G.height G.valid G.alive G.level i
  have U:=G.six.1
  exact ⟨⟨s.val,by omega⟩,J⟩

theorem Micro.shape (G:Micro b z C):regular (panel z C 1):=by
  obtain ⟨_,X,Y⟩:=low G.height G.valid G.alive G.level
  have W:=row_two (padding G.height.lip G.valid) X Y G.level
  rw [G.six.1,G.six.2,G.five.1,G.five.2] at W
  choose L K using G.row
  have D:panel z C 1=fun i=>saved (minor (L i)):=funext K
  have T:=screened (X:=6) (Y:=6) (S:=fun i=>minor (L i)) D W
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨U,V⟩:=beam_le W
  rw [D,match_grid] at T U V ⊢
  exact regular_grid (L 0) (L 1) (L 2) T U V

end Torus.Pencil.Arbor.Depth.Wave
