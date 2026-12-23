import TorusFiveArborBranchRayGroupNine
namespace Torus.Pencil.Arbor.Depth.BranchRay.Groups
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
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled

def Cap (A:F) (s:ℕ) : ℕ→(ℕ→F)→Prop
  | 0,f=>groupSize 3 2 f A≤s
  | m+1,f=>∀i:F,Cap A s m (f ∘ put i)

theorem Cap.down (M:Cap A s (m+1) f) (i:F):Cap A s m (f ∘ put i):=M i

theorem Cap.total (M:Cap A s m f):groupSize 3 (m+2) f A≤3^m*s:=by
  induction m generalizing f with
  | zero=>rw [pow_zero,one_mul];exact M
  | succ m ih=>
    rw [show m+1+2=m+2+1 by omega,sizes,sum3,pow_succ',mul_assoc]
    have :=ih (M.down 0)
    have :=ih (M.down 1)
    have :=ih (M.down 2)
    omega

theorem Cap.small (M:Cap A s m f) (Q:s<9):groupSize 3 (m+2) f A<3^(m+2):=
  M.total.trans_lt (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left Q (by positivity))

theorem Cap.lower (M:Cap B s m f) (V:Binary (m+2) f A B) (N:A≠B):
    3^(m+2)≤groupSize 3 (m+2) f A+3^m*s:=by
  exact (V.total N).ge.trans (Nat.add_le_add_left M.total _)

structure Band (m s:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A B:F) : Prop extends Node (m+1) z f A B where
  level:s<9
  left:Cap A s m f
  right:Cap B s m f

theorem Band.swap (G:Band 4 s z f A B):Band 4 s z f B A:=
  ⟨G.toNode.swap,G.level,G.right,G.left⟩

theorem Band.down (G:Band (m+1) s z f A B) (i:F):
    Band m s (child z i) (f ∘ put i) A B:=
  ⟨G.toNode.down (fun l=>(G.left.down l).small G.level) i,G.level,G.left.down i,G.right.down i⟩

theorem Band.cell (G:Band 4 s z f A B) (i l:F):
    Band 2 s (localz z i l) (localf f i l) A B:=(G.down i).down l

theorem Band.initial (G:Band 4 s z f A B):Ceiling f A (3*s):=
  fun i l h=>((G.cell i l).down h).left.total

theorem Band.upper (G:Band 0 s z f A B):groupSize 3 2 f A≤s:=G.left

theorem Band.lower (G:Band 0 s z f A B):9≤groupSize 3 2 f A+s:=by
  have K:=G.right.lower G.binary G.ne
  norm_num at K
  exact K
end Torus.Pencil.Arbor.Depth.BranchRay.Groups
