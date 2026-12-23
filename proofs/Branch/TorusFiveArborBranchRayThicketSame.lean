import TorusFiveArborBranchRayThicketDense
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


theorem Wind.nine (G:Wind 1 D z f A) (H:Lip 3 z)
    (T:Tint 3 2 1 z f) (J:1<D) (P:4≤groupSize 3 2 f A):
    Gain 2 D z f A:=by
  have K (i:F):PartialPrefix 3 1 D (child z i) (f ∘ put i) A:=by
    intro x X C y Y E
    have :=subfit H G.fit i _ X C _ Y E (by simp)
    rw [zero_add] at this
    exact this
  refine ⟨?_,fun i=>⟨K i,fun _=>trivial⟩⟩
  obtain ⟨i,_,U⟩:=highest f A 1
  norm_num only [Nat.reduceAdd] at U
  have V:2≤groupSize 3 1 (f ∘ put i) A:=by unfold matrix at U;omega
  suffices M:∀d:ℕ,1<d→d≤D→PartialPrefix 3 2 d z f A from M D J le_rfl
  intro d L
  induction d,L using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d L ih=>
    intro W
    have Z:PartialPrefix 3 1 d (child z i) (f ∘ put i) A:=by
      intro x X C y Y E
      exact (pow_dvd_pow _ (show d≤D by omega)).trans (K i _ X C _ Y E)
    apply Peak.gather H (ih (by omega)) Z (by omega)
    intro r R x X C
    have :=G.rate d L W _ R x X C
    norm_num only [Nat.reduceAdd,Nat.reducePow] at this ⊢
    omega

def Same (A B:F):ℕ→(ℕ→F)→Prop
  | 0,f=>4≤groupSize 3 2 f A ∧ 4≤groupSize 3 2 f B ∧ Dense 1 f A
  | m+1,f=>∀i:F,Same A B m (f ∘ put i)

theorem Same.down (P:Same A B (m+1) f) (i:F):Same A B m (f ∘ put i):=P i

theorem Same.mass (P:Same A B m f):
    4*3^m≤groupSize 3 (m+2) f A ∧ 4*3^m≤groupSize 3 (m+2) f B:=by
  induction m generalizing f with
  | zero=>exact ⟨P.1,P.2.1⟩
  | succ m ih=>
    rw [matrix_sum f (m+2),matrix_sum f (m+2),sumcol,sumcol,pow_succ']
    have K:=ih (P.down 0)
    have J:=ih (P.down 1)
    have M:=ih (P.down 2)
    unfold matrix
    omega

theorem Same.dense (P:Same A B m f):Dense (m+1) f A:=by
  induction m generalizing f with
  | zero=>exact P.2.2
  | succ m ih=>
    choose N K W using fun i:F=>ih (P.down i)
    refine ⟨_,?_,Quorum.Pack.join W⟩
    rw [sum3,pow_succ']
    have :=K 0;have :=K 1;have :=K 2
    omega

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
