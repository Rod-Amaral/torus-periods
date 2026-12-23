import TorusFiveArborBranchRayThicketRatio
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


theorem late_nine (G:Wind 2 D z f A) (H:Lip 3 z)
    (J:2<D) (P:4≤matrix f 2 i A)
    (V:PartialPrefix 3 2 3 (child z i) (f ∘ put i) A):Gain 2 D (child z i) (f ∘ put i) A:=by
  have K (l:F):PartialPrefix 3 1 D (child (child z i) l) ((f ∘ put i) ∘ put l) A:=by
    intro x X C y Y E
    have :=subfit (Lip.sub H i) (subfit H G.fit i) l _ X C _ Y E (by simp)
    rw [zero_add] at this
    exact this
  refine ⟨?_,fun l=>⟨K l,fun _=>trivial⟩⟩
  obtain ⟨l,_,U⟩:=highest (f ∘ put i) A 1
  norm_num only [Nat.reduceAdd] at U
  have W:2≤groupSize 3 1 ((f ∘ put i) ∘ put l) A:=by unfold matrix at U P;omega
  suffices M:∀d:ℕ,2<d→d≤D→PartialPrefix 3 2 d (child z i) (f ∘ put i) A from M D J le_rfl
  intro d L
  induction d,L using Nat.le_induction with
  | base=>exact fun _=>V
  | succ d L ih=>
    intro W₁
    have Z:PartialPrefix 3 1 d (child (child z i) l) ((f ∘ put i) ∘ put l) A:=by
      intro x X C y Y E
      exact (pow_dvd_pow _ (show d≤D by omega)).trans (K l _ X C _ Y E)
    apply Peak.gather (Lip.sub H i) (ih (by omega)) Z (by omega)
    intro r R x X C
    have :=G.rate d L W₁ _ R _ (put_lt i X) C
    rw [load_step H] at this
    norm_num only [Nat.reduceAdd,Nat.reducePow] at this ⊢
    omega

theorem lone (G:groupSize 3 (a+1) f A≤1) (D:ℕ) (H:Lip 3 z):Gain (a+1) D z f A:=by
  induction a generalizing z f with
  | zero=>
    refine ⟨?_,fun _=>trivial⟩
    intro x X C y Y E
    have R:x=y:=card_le_one.mp G x (mem_filter.mpr ⟨mem_range.mpr X,C⟩)
      y (mem_filter.mpr ⟨mem_range.mpr Y,E⟩)
    rw [R,sub_self];simp
  | succ a ih=>
    refine ⟨?_,?_⟩
    · intro x X C y Y E
      have R:x=y:=card_le_one.mp G x (mem_filter.mpr ⟨mem_range.mpr X,C⟩)
        y (mem_filter.mpr ⟨mem_range.mpr Y,E⟩)
      rw [R,sub_self];simp
    intro i
    apply ih _ (Lip.sub H i)
    rw [row_sum (i:=i) _ _ _ zero_ne_one] at G
    omega

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
