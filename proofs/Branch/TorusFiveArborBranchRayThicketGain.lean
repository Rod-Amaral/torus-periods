import TorusFiveArborBranchRayThicketSame
namespace Torus.Pencil.Arbor.Depth.BranchRay.Thicket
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


theorem Same.gain (P:Same A B m f) (G:Wind (m+1) D z f A)
    (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) (m+1) z f)
    (J:m+1<D) (O:A≠B):Gain (m+2) D z f A:=by
  induction m generalizing z f n with
  | zero=>exact G.nine H.lip T J P.1
  | succ m ih=>
    have h₁:=H.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    apply G.join H.lip T (fun i=>(P.down i).dense) _ J
    have V (l:F):4*3^(m+2)≤9*matrix f (m+2) l B:=by
      have :=(P.down l).mass.2
      unfold matrix
      rw [pow_succ',pow_succ']
      omega
    intro i
    exact ih (P.down i) (G.down H T O V i) (H.restrict i) (T.down H.lip i) (by omega)

theorem Same.fit (P:Same A B 4 f) (H:Feasible 3 6 n z) (T:Tint 3 6 5 z f)
    (Q:OpenTips 5 f) (O:A≠B):Fit 5 6 z f A:=by
  obtain ⟨L,G⟩:=ready243.rows H T Q
  apply Fit.join H.lip
  intro i
  have P₁ (l:F):108≤groupSize 3 5 (f ∘ put l) B:=(P.down l).mass.2
  have J:(L i).win A<3^4:=by
    rcases lt_or_eq_of_le ((G i).most A) with K|K
    · exact K
    have W:=G.uniform K
    obtain ⟨C,Z,Y⟩:=Torus.Pencil.Trio.other O
    have E:=sum3labels (f ∘ put i) 5 O Y.symm Z.symm
    have :=P₁ i
    norm_num at W E ⊢
    omega
  apply ((G i).fit A J).raise
  intro r R x X C
  have V:Visible 3 5 f i A:=by
    apply Visible.of_common O
    intro l _
    obtain ⟨y,Y⟩:=card_pos.mp (lt_of_lt_of_le (by decide:0<108) (P₁ l))
    obtain ⟨U,D⟩:=mem_filter.mp Y
    exact ⟨y,mem_range.mp U,D⟩
  obtain ⟨l,E,w,W,D⟩:=V r R
  have E₁:0<groupSize 3 5 (f ∘ put l) (f (put l w)):=card_pos.mpr
    ⟨w,mem_filter.mpr ⟨mem_range.mpr W,show f (put l w)=f (put l w) from rfl⟩⟩
  have K:=anchor_count T (i:=i) X C E (r:=r) (A:=A) (U₀:=f (put l w)) (by linear_combination -D)
  have L₁:=load_any (d:=5) H.free (put_lt i X) R
  rw [load_step H.lip] at L₁
  norm_num at L₁ ⊢;omega

theorem Same.impossible (P:Same A B 4 f) (H:Feasible 3 6 14 z) (T:Tint 3 6 5 z f)
    (Q:OpenTips 5 f) (O:A≠B):False:=by
  have G:=P.gain (Wind.root (P.fit H T Q O)) H T (by decide) O
  have J:=Canopy.bound729 H G
  have :=P.mass.1
  norm_num at this
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
