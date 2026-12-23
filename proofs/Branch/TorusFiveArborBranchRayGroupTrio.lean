import TorusFiveArborBranchRayGroupNode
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

theorem enough (Q:3^m≤groupSize 3 m f A):Solid 3 m f A:=by
  intro y Y
  by_contra N
  have H:0<away 3 m f A:=card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,N⟩⟩
  have :=away_sum 3 m f A
  omega

theorem Node.one (G:Node 0 z f A B):Gain 1 6 z f A:=by
  refine ⟨Sector.assemble G.shield G.good.lip G.tint ?_ ?_ (by decide),fun _=>trivial⟩
  · intro l x X C
    rw [Sector.solid G.tint G.good.lip X C];decide
  intro l x X _ y Y _
  rw [pow_zero] at X Y
  rw [show y=x by omega,sub_self]
  exact dvd_zero _

theorem Node.opened (G:Node m z f A B):OpenLevels 3 m m 6 z f A:=
  fun d K W=>⟨1,one_ne_zero,fun x X C=>G.margin d K W _ one_ne_zero x X C⟩

theorem Node.mono (G:Node 1 z f A B) (U:groupSize 3 2 f A<9)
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
  have L:=G.opened.step G.good G.tint O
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

theorem Node.mono_share (G:Node 1 z f A B) (U:groupSize 3 2 f A<9)
    (Q:3≤groupSize 3 1 (f ∘ put i) A):
    PartialPrefix 3 2 6 z f A:=
  G.margin.dominate G.good.lip G.tint (by decide) (G.mono U Q).share Q (by decide)
end Torus.Pencil.Arbor.Depth.BranchRay.Groups
