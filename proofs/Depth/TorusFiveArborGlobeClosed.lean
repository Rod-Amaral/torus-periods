import TorusFiveArborGlobeTight
namespace Torus.Pencil.Arbor.Depth.Globe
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

theorem match_grid (S:F→Fin 24): (fun i=>saved (S i)) = grid (S 0) (S 1) (S 2):=by
  funext i
  rcases Trio.cases3 i with rfl|rfl|rfl <;> rfl

theorem excluded (V:Viable M p q X Y) (D:M=fun i=>saved (S i))
    (W:∀i,(S i).val<12 ∨ (X=9 ∧ Y=9)):False:=by
  by_cases J:X+Y=18
  · have Z:=tight V D true (fun _=>J)
    let L (i:F):Fin 6:=⟨(S i).val-18,by have:=(S i).isLt;omega⟩
    have H (i:F):S i=finalSix (L i):=by
      have:=no_large V D J i
      apply Fin.ext
      dsimp [finalSix,L]
      omega
    rw [D,match_grid,H 0,H 1,H 2] at Z
    exact terminal_grid _ _ _ Z
  have Z:=tight V D false (by simp)
  have E (i:F):(S i).val<12:=by have:=W i;omega
  let L (i:F):Fin 12:=⟨(S i).val,E i⟩
  have H (i:F):S i=minor (L i):=rfl
  rw [D,match_grid,H 0,H 1,H 2] at Z
  exact small_grid _ _ _ Z

end Torus.Pencil.Arbor.Depth.Globe
