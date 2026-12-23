import TorusFiveArborAtriumTrace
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
open Torus.Pencil.Arbor.Depth.BranchRay
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}

-- Adapted from TorusFiveArborBranchRayMatrixClan for a row with two exterior colors.
structure Pane (z:ℕ→ℤ) (f:ℕ→F) (A B i l:F) (x:ℕ):Prop where
  node:Shell z f A B
  all:Solid 3 3 (f ∘ put i) A
  ne:l≠i
  ext:x<27
  opp:f (put l x)=B
  budget:Flow.Budget 3 3 3 4 5 z
  friend:∃o:F,o≠i ∧ Solid 3 3 (f ∘ put o) A

theorem Pane.good (G:Pane z f A B i l x):Feasible 3 3 11 (child z i):=
  G.node.good.restrict i

theorem Pane.fee (G:Pane z f A B i l x):Flow.Budget 3 2 4 3 5 (child z i):=
  G.budget.down G.node.good (prefix_tint G.node.tint) i

theorem Pane.prefix (G:Pane z f A B i l x):Prefix 3 3 3 (child z i):=
  fun _ U _ Y=>((G.node.tint.down G.node.good.lip i).diff U Y).mp ((G.all _ U).trans (G.all _ Y).symm)

theorem Pane.color (G:Pane z f A B i l x):Tint 3 3 3 (child z i) (BranchRay.Matrix.next z i):=by
  intro u U v Y
  have E:=(G.node.tint.diff (put_lt i U) (put_lt i Y)).mp ((G.all _ U).trans (G.all _ Y).symm)
  obtain ⟨w,Q,R⟩:=tint_diff (p:=3) E
  have W:w ≡ (tint 3 4 z (put i v)).val - ((tint 3 4 z (put i u)).val:ℤ) [ZMOD (3:ℤ)]:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_eq_intCast_iff]
    simpa using R
  rw [dy G.node.good.lip] at Q
  norm_num at Q
  have K:child z i v-child z i u=3^3*w:=by norm_num;omega
  rw [K,pow_succ]
  exact W.mul_left'

theorem Pane.room (G:Pane z f A B i l x):Room 3 2 3 (child z i):=
  (G.node.tint.open_at G.node.good (i:=i) G.ne G.ext
    (A:=A) (fun W=>G.node.ne (W.symm.trans G.opp))).fill G.all

theorem Pane.variant (G:Pane z f A B i l x) (h:F):¬Solid 3 3 (BranchRay.Matrix.next z i) h:=by
  intro S
  apply WindowA.impossible (z:=z) (f:=f) (A:=A) (B:=B) (i:=i) (l:=l) (x:=x)
  exact ⟨G.node,G.all,fun _ U _ Y=>(G.color.diff U Y).mp ((S _ U).trans (S _ Y).symm),
    G.ne,G.ext,G.opp⟩


-- Adapted from TorusFiveArborBranchRayMatrixTrio for a row with two exterior colors.
theorem Pane.nine (G:Pane z f A B i l x) (h u:F):
    ¬Solid 3 2 (BranchRay.Matrix.next z i ∘ put h) u:=fun S=>G.variant u (one_color G.good G.color G.room S)

theorem Pane.low (G:Pane z f A B i l x) (h:F) (Y:y<3^2):
    need 2 4 3 (child (child z i) h) y ≤9:=by
  let c:ℕ→F:=fun _=>0
  have H:Solid 3 3 c 0:=fun _ _=>rfl
  have J:Solid 3 2 (c ∘ put h) 0:=fun _ _=>rfl
  have P:PartialPrefix 3 3 3 (child z i) c 0:=fun u U _ v V _=>G.prefix u U v V
  have K:=price_step G.good.lip P (i:=h) Y rfl 4
  have W:=G.fee.three (put_lt h Y)
  rw [full_size H,full_size J] at K
  norm_num at K W
  omega

theorem Pane.has_other (G:Pane z f A B i l x)
    (S:Solid 3 1 ((BranchRay.Matrix.next z i ∘ put h) ∘ put o) U₀):
    Beyond 3 1 (BranchRay.Matrix.next z i ∘ put h) o U₀:=by
  by_contra K
  apply G.nine h U₀
  unfold Beyond at K
  push Not at K
  intro y Y
  obtain ⟨j,u,U,rfl⟩:=breakdown Y
  by_cases L:j=o
  · subst j;exact S _ U
  exact K j L u U

theorem Pane.trio (G:Pane z f A B i l x)
    (S:Solid 3 1 ((BranchRay.Matrix.next z i ∘ put h) ∘ put o) U₀):
    groupSize 3 2 (BranchRay.Matrix.next z i ∘ put h) U₀≤3:=by
  have H:=G.good.restrict h
  have T:=G.color.down G.good.lip h
  have V:=H.restrict o
  have U:=T.down H.lip o
  have P:Prefix 3 1 2 (child (child (child z i) h) o):=
    fun _ X _ Y=>(U.diff X Y).mp ((S _ X).trans (S _ Y).symm)
  obtain ⟨l,L,u,Y,N⟩:=G.has_other S
  obtain ⟨r,R,M⟩:=(T.open_at H L Y N).fill S
  have Z:=prefixSilent V P R (by
    intro w W
    have :=M w W
    norm_num at this
    exact this)
  have D:Gain 1 3 (child (child (child z i) h) o) ((BranchRay.Matrix.next z i ∘ put h) ∘ put o) U₀:=
    ⟨fun y X _ v V₁ _=>Z.decide_more (by decide) V 0 y X v V₁ (by simp),fun _=>trivial⟩
  obtain ⟨w,W,C,K⟩:=Reserve.start (k:=0) (b:=4) (D:=3) V D S
  have E:=price_step H.lip (agree_digit T U₀) (i:=o) W C 4
  have J:=G.low h (put_lt o W)
  rw [full_size S] at E
  norm_num [penalty] at E K
  omega

end Torus.Pencil.Arbor.Depth.Atrium
