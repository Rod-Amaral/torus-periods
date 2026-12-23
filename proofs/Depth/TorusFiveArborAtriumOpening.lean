import TorusFiveArborBowerConclusion
namespace Torus.Pencil.Arbor.Depth.Atrium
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
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
open Torus.Pencil.Arbor.Depth.Bower
variable {C₀ C₁ : F}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

-- Adapted from TorusFiveArborBranchRayApexBlock for a row with two exterior colors.
structure WindowA (z:ℕ→ℤ) (f:ℕ→F) (A B i l:F) (x:ℕ):Prop where
  node:Shell z f A B
  all:Solid 3 3 (f ∘ put i) A
  constant:Prefix 3 3 4 (child z i)
  ne:l≠i
  ext:x<27
  opp:f (put l x)=B

theorem WindowA.quiet (G:WindowA z f A B i l x):Quiet 3 3 (child z i):=
  quiet_prefix (Lip.sub G.node.good.lip i)
    (fun u U v Y=>(pow_dvd_pow _ (by decide:3≤4)).trans (G.constant _ U _ Y))

theorem WindowA.good (G:WindowA z f A B i l x):Feasible 3 3 10 (BranchRay.Apex.lower z i):=
  (G.node.good.restrict i).cut G.quiet

theorem WindowA.diff (G:WindowA z f A B i l x) (Y:y<27) (W:w<27):
    z (put i w)-z (put i y)=9*(BranchRay.Apex.lower z i w-BranchRay.Apex.lower z i y):=by
  rw [dy G.node.good.lip,cut_diff (Lip.sub G.node.good.lip i) G.quiet Y W,
    ←mul_assoc]
  rfl

theorem WindowA.pre (G:WindowA z f A B i l x):Prefix 3 3 3 (BranchRay.Apex.lower z i):=by
  intro u U v Y
  have K:=G.constant _ U _ Y
  rw [cut_diff (Lip.sub G.node.good.lip i) G.quiet U Y,pow_succ'] at K
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp K

theorem WindowA.edge (G:WindowA z f A B i l x) (R:r≠0) (Y:y<27):
    load 3 3 r (BranchRay.Apex.lower z i) y<9:=by
  have M:=G.node.margin 4 (by decide) (by decide) r R _ (put_lt (a:=3) i Y) (G.all _ Y)
  rw [load_step G.node.good.lip,shift_load (Lip.sub G.node.good.lip i) G.quiet 3 r Y] at M
  unfold BranchRay.Apex.lower
  omega

theorem WindowA.opened (G:WindowA z f A B i l x) (K:1<d) (W:d<5) (h:F):
    Room 3 1 d (child (BranchRay.Apex.lower z i) h):=by
  have E:=G.node.opened.step G.node.good G.node.tint (i:=i)
    ⟨l,G.ne,x,G.ext,fun Y=>G.node.ne (Y.symm.trans G.opp)⟩
  obtain ⟨r,R,V⟩:=(E (d+1) (by omega) (by omega)).fill G.all
  refine ⟨r,R,fun y Y=>?_⟩
  have L:=V _ (put_lt h Y)
  rw [shift_load (Lip.sub G.node.good.lip i) G.quiet d r (put_lt h Y)] at L
  change load 3 d r (BranchRay.Apex.lower z i) (put h y)<3^2 at L
  rw [load_step G.good.lip] at L
  norm_num at L ⊢
  omega


-- Adapted from TorusFiveArborBranchRayApexProject for a row with two exterior colors.
theorem WindowA.transfer (G:WindowA z f A B i l x) (Y:y<27) (W:w<27)
    (V:(3:ℤ)^j∣(w:ℤ)-y ∧
      matchAt 3 d j r ((w:ℤ)-y) (BranchRay.Apex.lower z i w-BranchRay.Apex.lower z i y)):
    (3:ℤ)^(j+1)∣(put i w:ℤ)-put i y ∧
      matchAt 3 (d+1) (j+1) r ((put i w:ℤ)-put i y) (z (put i w)-z (put i y)):=by
  rw [dx,G.diff Y W,pow_succ']
  refine ⟨mul_dvd_mul_left _ V.1,?_⟩
  rw [matchAt,show j+1+1+(d+1)=2+(j+1+d) by omega,pow_add _ 2,
    show (↑(3:ℕ):ℤ)^(d+1)*r.val*(↑(3:ℕ)*((w:ℤ)-y))=
      ↑(3:ℕ)^2*(↑(3:ℕ)^d*r.val*((w:ℤ)-y)) by rw [pow_succ];ring]
  exact Int.ModEq.mul_left' V.2

theorem WindowA.project (G:WindowA z f A B i l x)
    (D:d=3 ∨ d=2 ∧ A-B=r*(i-l)) (R:r≠0)
    (Y:y<27) (J:j<3) (S:U⊆range 27)
    (V:∀w∈U,(3:ℤ)^j∣(w:ℤ)-y ∧
      matchAt 3 d j r ((w:ℤ)-y) (BranchRay.Apex.lower z i w-BranchRay.Apex.lower z i y)):
    U.card≤3^(3-(j+1)):=by
  have P:U.image (put i)⊆range (3^4):=by
    intro w W
    obtain ⟨u,T,rfl⟩:=mem_image.mp W
    exact mem_range.mpr (put_lt i (mem_range.mp (S T)))
  have L:∀w∈U.image (put i),(3:ℤ)^(j+1)∣(w:ℤ)-put i y ∧
      matchAt 3 (d+1) (j+1) r ((w:ℤ)-put i y) (z w-z (put i y)):=by
    intro w W
    obtain ⟨u,T,rfl⟩:=mem_image.mp W
    exact G.transfer Y (mem_range.mp (S T)) (V _ T)
  rw [←card_image_of_injective U (put_injective i),
    show 3-(j+1)=4-(j+1+1) by omega]
  rcases D with rfl|⟨rfl,D⟩
  · exact G.node.shield 4 (by decide) (by decide) r R _ (put_lt (a:=3) i Y) (G.all _ Y)
      (j+1) (by omega) _ P L
  obtain ⟨E,K⟩:=aim G.node.tint (I:=i) (L:=l) Y G.ext (G.all _ Y) G.opp D G.ne
  exact projection G.node.good.free (put_lt (a:=3) l G.ext) E R K (by omega) (by omega) P L


-- Adapted from TorusFiveArborBranchRayApexSurface for a row with two exterior colors.
theorem WindowA.surface (G:WindowA z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)):
    Surface (BranchRay.Apex.lower z i) r:=by
  refine ⟨G.good,G.pre,R,fun _ Q _ Y=>G.edge Q Y,fun _ K W=>G.opened K W,?_⟩
  intro q Q d D y Y j J U S V
  apply G.project _ Q Y J S V
  rcases D with D|⟨D,rfl⟩
  · exact Or.inl D
  exact Or.inr ⟨D,E⟩

end Torus.Pencil.Arbor.Depth.Atrium
