import TorusFiveArborBranchRayFenSmall
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fen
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


/-- A set of aligned representatives filling one input residue modulo nine. -/
def Mass (k d:ℕ) (z:ℕ→ℤ) (x a:ℕ):Prop :=
  ∃U:Finset ℕ,U⊆range (3^(k+2)) ∧ a≤U.card ∧
    ∀w∈U,(3:ℤ)^2∣(w:ℤ)-x ∧ (3:ℤ)^(d+2)∣z w-z x

theorem Mass.reject (V:Mass k d z x a) (W:Mass k d z y b) (P:3^k<a+b)
    (L:¬(3:ℤ)∣(y:ℤ)-x) (K:Bound 3 (k+2) d q 2 z x):
    ¬fits 3 2 d q ((y:ℤ)-x) (z y-z x):=by
  intro F₁
  obtain ⟨U,S,C,P₁⟩:=V
  obtain ⟨V,Z,D,P₂⟩:=W
  have E:Disjoint U V:=by
    apply disjoint_left.mpr
    intro w X Y
    have B₁:=dvd_sub (P₁ _ X).1 (P₂ _ Y).1
    apply L
    simpa using (pow_dvd_pow _ (show 1≤2 by decide)).trans B₁
  have A:Chord.Near 2 d q z x y:=F₁
  have M:=K 0 (by omega) _ (union_subset S Z) (by
    intro w X
    refine ⟨by simp,?_⟩
    rcases mem_union.mp X with R|R
    · exact Chord.Near.of_shared (P₁ _ R).1 (by rw [add_comm];exact (P₁ _ R).2)
    exact A.follow (Chord.Near.of_shared (P₂ _ R).1 (by rw [add_comm];exact (P₂ _ R).2)))
  rw [card_union_of_disjoint E,show k+2-(0+2)=k by omega] at M
  omega

theorem incompatible (G:Rich (k+2) t D z f A) (K:t<d) (V:d<D)
    (X:x<3^(k+2)) (C:f x=A) (R:r≠0)
    (L:¬(3:ℤ)∣(y:ℤ)-x) (M:(3:ℤ)∣(v:ℤ)-y) (N:¬(3:ℤ)^2∣(v:ℤ)-y)
    (P:(3:ℤ)^(d+2)∣z v-z y) (E:Mass k d z x a)
    (U₁:Mass k d z y b) (U₂:Mass k d z v b) (J:3^k<a+b)
    (H:matchAt 3 d 0 r ((y:ℤ)-x) (z y-z x)):False:=by
  obtain ⟨q,q',U,U',N',B₁,B₂⟩:=G d K V r R x X C
  have Y:¬(3:ℤ)∣(v:ℤ)-x:=by
    intro I
    apply L
    simpa using dvd_sub I M
  have K₁:(3:ℤ)∣((v:ℤ)-x)-((y:ℤ)-x):=by simpa using M
  have K₂:¬(3:ℤ)^2∣((v:ℤ)-x)-((y:ℤ)-x):=by simpa using N
  rcases BranchRay.choices R U U' N' L K₁ K₂ H with T|T|T|T
  · exact E.reject U₁ J L B₁ T
  · exact E.reject U₁ J L B₂ T
  · exact E.reject U₂ J Y B₁ (transfer_output P T)
  exact E.reject U₂ J Y B₂ (transfer_output P T)

end Torus.Pencil.Arbor.Depth.BranchRay.Fen
