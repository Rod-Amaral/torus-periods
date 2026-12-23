import TorusFiveArborBranchRayPureClass
namespace Torus.Pencil.Arbor.Depth.BranchRay.Apex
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
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}

def lower (z:ℕ→ℤ) (i:F):ℕ→ℤ:=Torus.Tree.cut 3 3 (child z i)

structure Block (z:ℕ→ℤ) (f:ℕ→F) (A B i l:F) (x:ℕ):Prop where
  node:Node 3 z f A B
  all:Solid 3 3 (f ∘ put i) A
  constant:Prefix 3 3 4 (child z i)
  ne:l≠i
  ext:x<27
  opp:f (put l x)=B

theorem Block.quiet (G:Block z f A B i l x):Quiet 3 3 (child z i):=
  quiet_prefix (Lip.sub G.node.good.lip i)
    (fun u U v Y=>(pow_dvd_pow _ (by decide:3≤4)).trans (G.constant _ U _ Y))

theorem Block.good (G:Block z f A B i l x):Feasible 3 3 10 (lower z i):=
  (G.node.good.restrict i).cut G.quiet

theorem Block.diff (G:Block z f A B i l x) (Y:y<27) (W:w<27):
    z (put i w)-z (put i y)=9*(lower z i w-lower z i y):=by
  rw [dy G.node.good.lip,cut_diff (Lip.sub G.node.good.lip i) G.quiet Y W,
    ←mul_assoc]
  rfl

theorem Block.pre (G:Block z f A B i l x):Prefix 3 3 3 (lower z i):=by
  intro u U v Y
  have K:=G.constant _ U _ Y
  rw [cut_diff (Lip.sub G.node.good.lip i) G.quiet U Y,pow_succ'] at K
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp K

theorem Block.edge (G:Block z f A B i l x) (R:r≠0) (Y:y<27):
    load 3 3 r (lower z i) y<9:=by
  have M:=G.node.margin 4 (by decide) (by decide) r R _ (put_lt (a:=3) i Y) (G.all _ Y)
  rw [load_step G.node.good.lip,shift_load (Lip.sub G.node.good.lip i) G.quiet 3 r Y] at M
  unfold lower
  norm_num at M;omega

theorem Block.opened (G:Block z f A B i l x) (K:1<d) (W:d<5) (h:F):
    Room 3 1 d (child (lower z i) h):=by
  have E:=G.node.opened.step G.node.good G.node.tint (i:=i)
    ⟨l,G.ne,x,G.ext,fun Y=>G.node.ne (Y.symm.trans G.opp)⟩
  obtain ⟨r,R,V⟩:=(E (d+1) (by omega) (by omega)).fill G.all
  refine ⟨r,R,fun y Y=>?_⟩
  have L:=V _ (put_lt h Y)
  rw [shift_load (Lip.sub G.node.good.lip i) G.quiet d r (put_lt h Y)] at L
  change load 3 d r (lower z i) (put h y)<3^2 at L
  rw [load_step G.good.lip] at L
  norm_num at L ⊢
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Apex
