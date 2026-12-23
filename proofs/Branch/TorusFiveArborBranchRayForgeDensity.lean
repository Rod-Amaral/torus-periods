import TorusFiveArborBranchRayForgeProject
namespace Torus.Pencil.Arbor.Depth.BranchRay.Forge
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest

theorem monochrome (H:Feasible 3 3 n z) (T:Tint 3 3 2 z g)
    (D:∀h u:F,3∣matrix g 2 h u) (R:r≠0)
    (U:∀x<3^3,load 3 2 r z x≤5):Prefix 3 3 3 z:=by
  by_cases W:∃i u:F,6<matrix g 2 i u
  · obtain ⟨i,u,W⟩:=W
    have :=D i u
    have Q:Solid 3 2 (g ∘ put i) u:=Groups.enough (show 3^2≤matrix g 2 i u by omega)
    have S:=Matrix.one_color H T
      ⟨r,R,fun x X=>lt_of_le_of_lt (U x X) (by decide)⟩ Q
    exact fun x X y Y=>(T.diff X Y).mp ((S x X).trans (S y Y).symm)
  push Not at W
  have E:=diagonal H T D U (by decide:(0:F)≠1) (by decide:(0:F)≠2) (by decide) W
  have L (l s:F):matrix g 2 l (0+s)+matrix g 2 l (1+s)+matrix g 2 l (2+s)=3^2:=
    total _ _ _ (by simp) (by simp;decide) (by simp;decide)
  have L₁:=L 0 0
  simp only [add_zero] at L₁
  have L₂:=L 1 (r*(1-0))
  have L₃:=L 2 (r*(2-0))
  have :=E 0
  have :=E 1
  have :=E 2
  omega

theorem over27 (H:Feasible 3 3 11 z)
    (Q:Flow.Budget 3 2 5 2 7 z) (P:Prefix 3 3 3 z)
    (R:r≠0) (U:∀x<3^3,load 3 2 r z x≤5):False:=by
  have J (i:F):Silent 3 1 3 (child z i):=by
    have M:=P.down H.lip i
    apply prefixSilent (H.restrict i) M R
    apply M.gap (H.restrict i).lip
    intro x X
    have K:=U _ (put_lt i X)
    rw [load_step H.lip] at K
    norm_num only [Nat.reducePow,Nat.reduceAdd] at K ⊢
    omega
  let f:ℕ→F:=fun _=>0
  have E:Solid 3 3 f 0:=fun _ _=>rfl
  have V:Gain 3 2 z f 0:=by
    refine ⟨fun x X _ y Y _=>(pow_dvd_pow _ (by decide:2≤3)).trans (P _ X _ Y),fun i=>?_⟩
    exact gain_of_silent (H.restrict i) (fun x X d K=>J i x X d (by omega))
  obtain ⟨x,X,_,W⟩:=Reserve.start (k:=2) (b:=5) (D:=2) H V E
  have :=Q.three X
  norm_num [Reserve.penalty] at W this
  omega

theorem small (G:Cup 2 4 2 7 z f)
    (S:Solid 3 3 (f ∘ put i) A) (I:i≠l) (U:A≠B)
    (P:∀h:F,0<matrix (f ∘ put l) 2 h B):matrix f 3 l B≤9:=by
  have H:=G.good.restrict i
  have D:Prefix 3 3 2 (child z i):=fun _ X _ Y=>
    ((G.tint.down G.good.lip i).diff X Y).mp ((S _ X).trans (S _ Y).symm)
  obtain ⟨g,T⟩:=D.tint
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr U.symm) (sub_ne_zero.mpr I.symm)
  by_contra! L
  have V (x:ℕ) (X:x<3^3):load 3 2 r (child z i) x≤5:=by
    have M:=Peak.limit G.good G.tint R (i:=i) (A:=A) X (S _ X)
    obtain ⟨h,K,J⟩:=Torus.Pencil.Trio.other I
    rw [rays_ext _ I J.symm K.symm,
      show A+r*(l-i)=B by rw [show r*(l-i)=B-A from div_mul_cancel₀ _ (sub_ne_zero.mpr I.symm),
        add_sub_cancel]] at M
    norm_num only [Nat.reducePow,Nat.reduceAdd] at M
    omega
  exact over27 H (G.budget.down G.good (prefix_tint G.tint) i)
    (monochrome H T (by_three G S I U P T) R V) R V

end Torus.Pencil.Arbor.Depth.BranchRay.Forge
