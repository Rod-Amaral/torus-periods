import TorusFiveArborBranchRayFrostDiverse
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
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


theorem full_gain (Q:OpenTips 2 f) (H:Feasible 3 3 (n+1) z) (T:Tint 3 3 2 z f)
    (G:Wind 2 D z f A) (J:2<D) (V:matrix f 2 i A=6):
    Gain 2 D (child z i) (f ∘ put i) A:=by
  have V₁:Fit 1 2 (child z i) (f ∘ put i) A:=by
    intro x X C y Y E U
    exact (pow_dvd_pow _ (show 1+2≤1+D by omega)).trans (subfit H.lip G.fit i _ X C _ Y E U)
  have L (l:F):matrix (f ∘ put i) 1 l A=2:=(Q.down i).level V l
  have U:=agree_digit (T.down H.lip i) A
  obtain ⟨r,R,S⟩:=OpenTips.shade (f:=f) (i:=i) (a:=0) (m:=1) Q H T
    (Reciprocal.Block.same 3 2 (child z i)) U
  exact late_nine G H.lip J (by omega:4≤matrix f 2 i A)
    (Screened.uniform (f:=f ∘ put i) S R (H.restrict i) U (fun l=>by rw [L];decide) (whole_pair V₁ L))

theorem full_prefix (Q:OpenTips 2 f) (H:Feasible 3 3 (n+1) z) (T:Tint 3 3 2 z f)
    (G:Wind 2 6 z f A) (V:matrix f 2 i A=6):
    PartialPrefix 3 3 6 z f A:=by
  have W:Margin 2 6 z f A:=by
    intro d U Y r R x X C
    have :=G.rate d U Y r R x X C
    norm_num at this ⊢
    omega
  exact W.dominate H.lip T (by decide) (full_gain Q H T G (by decide) V).share V.ge (by decide)

theorem peak_price (Q:OpenTips 2 f) (H:Feasible 3 3 11 z)
    (P:PartialPrefix 3 3 6 z f A)
    (G:Gain 2 6 (child z i) (f ∘ put i) A)
    (J:5≤matrix f 2 i A) (L:14≤groupSize 3 3 f A):
    Spire.Pressure 3 6 29 z f A:=by
  obtain ⟨x,X,C,K⟩:=price_seven (b:=1) (H.restrict i) (Q.down i) G J
  have W:=Groups.price_step H.lip P (i:=i) X C 1
  have U:groupSize 3 2 (f ∘ put i) A≤6:=(Q.down i).bound A
  exact ⟨P,_,put_lt i X,C,by norm_num only [Nat.reduceAdd] at W;omega⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
