import TorusFiveArborFlareRule
namespace Torus.Pencil.Arbor.Depth.Quorum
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
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {c:ℕ}

structure Poll where
  win:F→ℕ
  seen:F→ℕ

structure Scale (N:ℕ) (D:Poll):Prop where
  mass:∑u:F,D.win u=N
  total:∑u:F,D.seen u=2*N
  small:∀u:F,D.win u≤D.seen u
  room:∀u:F,D.seen u≤N
  few:∀u v w:F,u≠v→u≠w→v≠w→0<D.win u→0<D.win v→
    D.win w=0 ∧ 3*D.seen w≤N

structure Rules (N:ℕ) (L:F→Poll):Prop where
  child:∀i:F,Scale N (L i)
  first:∀i l h u v w:F,i≠l→i≠h→l≠h→u≠v→u≠w→v≠w→
    0<(L i).win u→(L l).win v+(L h).seen w≤N
  last:∀i l h u v w:F,i≠l→i≠h→l≠h→u≠v→u≠w→v≠w→
    0<(L h).seen w→(L i).win u+(L l).win v≤N

variable {L:F→Poll} {D:Poll}

theorem Scale.pair (G:Scale N D) (I:u≠v) (J:u≠w) (K:v≠w)
    (Q:0<D.win u) (R:0<D.win v):D.win u+D.win v=N:=by
  have E:=G.mass
  rwa [Braid.row _ I J K,(G.few u v w I J K Q R).1,add_zero] at E

theorem Scale.solo (G:Scale N D) (I:u≠v) (J:u≠w) (K:v≠w)
    (Q:D.win u=0) (R:D.win v=0):D.win w=N:=by
  have E:=G.mass
  rwa [Braid.row _ I J K,Q,R,zero_add,zero_add] at E

theorem Scale.avoid (G:Scale N D) (I:u≠v) (J:u≠w) (K:v≠w)
    (Q:D.seen u+D.seen v≤N):D.seen w=N:=by
  have E:=G.total
  rw [Braid.row _ I J K] at E
  have:=G.room w
  omega

theorem Scale.one (G:Scale N D) (R:D.win u=N):D.seen u=N:=
  Nat.le_antisymm (G.room u) (R ▸ G.small u)

end Torus.Pencil.Arbor.Depth.Quorum
