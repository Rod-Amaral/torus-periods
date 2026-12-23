import TorusFiveArborOrchardStand
namespace Torus.Pencil.Arbor.Depth.Orchard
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
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Sheaf
open Torus.Pencil.Arbor.Depth.Reciprocal
open Torus.Pencil.Arbor.Depth.Survey
open Torus.Pencil.Arbor.Depth.Screen
open Torus.Pencil.Arbor.Depth.BranchRay.Vale
open Torus.Pencil.Arbor.Depth.BranchRay.Prism
open Zebra (pocket pocket_info pocket_size track)
variable {C₀: F} {j₀ D₀ : ℕ}
open Torus.Pencil.Arbor.Depth.Confluence
variable {C₁:F} {k₁ k₂:ℕ}

theorem Stand.mono (G:Stand 1 5 z f) (U:groupSize 3 2 f A<9)
    (Q:3≤groupSize 3 1 (f ∘ put i) A):Gain 1 6 (child z i) (f ∘ put i) A:=by
  have S:Solid 3 1 (f ∘ put i) A:=enough Q
  have O:Beyond 3 1 f i A:=by
    by_contra P
    unfold Beyond at P
    push Not at P
    have V:Solid 3 2 f A:=by
      intro y Y
      obtain ⟨l,x,X,rfl⟩:=breakdown Y
      by_cases W:l=i
      · subst l;exact S _ X
      exact P l W x X
    exact U.ne (full_size V)
  have L:=(G.room A).step G.good G.tint O
  have T:=G.tint.down G.good.lip i
  have E:Prefix 3 1 1 (child z i):=
    fun x X y Y=>(T.diff X Y).mp ((S x X).trans (S y Y).symm)
  have H:=G.good.restrict i
  have V:Quiet 3 1 (child z i):=all_quiet H.lip E.flat (fun _=>zero_quiet 3 _)
  have Z:Silent 3 0 6 (child z i):=by
    apply spareChain H
    intro d D₁
    by_cases J:d=0
    · subst d
      refine ⟨1,one_ne_zero,fun x X=>?_⟩
      rw [V x X 1 (mem_units.mpr one_ne_zero)]
      decide
    exact (L d (by omega) D₁).fill S
  refine ⟨?_,fun _=>trivial⟩
  intro x X _ y Y _
  exact Z.decide_more (by decide) H 0 x X y Y (by simp)


theorem Stand.six (G:Stand 1 5 z f) (U:groupSize 3 2 f A<9)
    (Q:3≤groupSize 3 1 (f ∘ put i) A) {d:ℕ} (J:d≤6):
    Gain 1 d (child z i) (f ∘ put i) A:=by
  refine ⟨?_,fun _=>trivial⟩
  intro x X C y Y E
  exact (pow_dvd_pow _ J).trans ((G.mono U Q).share x X C y Y E)

theorem Stand.burden (G:Stand 2 4 z f) (W:Mixed 2 f)
    (K:3≤groupSize 3 1 ((f ∘ put i) ∘ put l) A) (E:Peak.Both (matrix f 2) i A):
    PartialPrefix 3 2 3 (child z i) (f ∘ put i) A ∧
    ∃x<3^2,f (put i x)=A ∧ matrix f 2 i A+6≤need 2 4 3 (child z i) x:=by
  have B:=G.down W i
  have U:groupSize 3 2 (f ∘ put i) A<9:=W.upper i A
  have M:Scaled.Tight 0 1 3 3 (child z i) (f ∘ put i) A:=by
    intro d D J r R x X C
    have V:=Peak.limit G.good G.tint R (i:=i) (A:=A) X C
    have :=Peak.positive E R
    rw [show d=2 by omega]
    norm_num only [Nat.reduceAdd]
    omega
  have S:Solid 3 1 ((f ∘ put i) ∘ put l) A:=Groups.enough K
  have Q:=B.six U K (by decide:3≤6)
  have P:=M.dominate B.good.lip B.tint (by decide) Q.share K (by decide)
  obtain ⟨x,X,C,D⟩:=Reserve.start (k:=0) (b:=4) (D:=3) (B.good.restrict l) Q S
  have Y:=price_step B.good.lip P (i:=l) X C 4
  rw [full_size S] at Y
  refine ⟨P,_,put_lt l X,C,?_⟩
  norm_num [penalty] at D Y
  unfold matrix
  omega

end Torus.Pencil.Arbor.Depth.Orchard
