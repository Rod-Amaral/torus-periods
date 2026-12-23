import TorusFiveArborBranchRayThicketLate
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


def Special (f:ℕ→F) (A B:F):Prop:=
  (∀i:F,3≤matrix f 2 i B) ∧ (∀i:F,matrix f 2 i A=6 ∨ matrix f 2 i A≤1) ∧
  ∃i:F,matrix f 2 i A=6

theorem Special.gain (M:Special f A B)
    (Q:OpenTips 2 f) (H:Feasible 3 3 n z) (T:Tint 3 3 2 z f)
    (G:Wind 2 D z f A) (J:2<D) (O:A≠B):Gain 3 D z f A:=by
  have K (i:F):Gain 2 D (child z i) (f ∘ put i) A:=by
    rcases M.2.1 i with V|V
    · obtain ⟨C,Z,Y⟩:=Torus.Pencil.Trio.other O
      have W:matrix f 2 i A+matrix f 2 i B+matrix f 2 i C=9:=sum3labels _ _ O Y.symm Z.symm
      have :=M.1 i
      have E:Binary 2 (f ∘ put i) A B:=Fern.absent O Y.symm Z.symm (by
        change matrix f 2 i C=0;omega)
      have V₁:Fit 1 2 (child z i) (f ∘ put i) A:=by
        have h₁:=H.high_odd (by decide)
        obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
        exact Fern.binary (H.restrict i) (T.down H.lip i) (Q.down i) E O
      have h₁:=H.high_odd (by decide)
      obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
      have L (l:F):matrix (f ∘ put i) 1 l A=2:=(Q.down i).level V l
      have U:=agree_digit (T.down H.lip i) A
      obtain ⟨r,R,S⟩:=OpenTips.shade (f:=f) (i:=i) (a:=0) (m:=1) Q H T
        (Reciprocal.Block.same 3 2 (child z i)) U
      exact late_nine G H.lip J (by omega:4≤matrix f 2 i A)
        (Screened.uniform (f:=f ∘ put i) S R (H.restrict i) U (fun l=>by rw [L];decide) (whole_pair V₁ L))
    exact lone (a:=1) V D (Lip.sub H.lip i)
  refine ⟨?_,K⟩
  obtain ⟨i,U⟩:=M.2.2
  unfold matrix at U
  suffices E:∀d:ℕ,2<d→d≤D→PartialPrefix 3 3 d z f A from E D J le_rfl
  intro d L
  induction d,L using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d L ih=>
    intro W
    have Z:PartialPrefix 3 2 d (child z i) (f ∘ put i) A:=by
      intro x X C y Y E
      exact (pow_dvd_pow _ (show d≤D by omega)).trans ((K i).share _ X C _ Y E)
    apply Peak.gather H.lip (ih (by omega)) Z (by omega)
    intro r R x X C
    have :=G.rate d L W _ R x X C
    norm_num only [Nat.reduceAdd,Nat.reducePow] at this ⊢
    omega

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
