import TorusFiveArborBranchRayFrostClose
namespace Torus.Pencil.Arbor.Depth.BranchRay.Floe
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

theorem capacity (H:Feasible 3 (a+2) n z) (X:x<3^(a+2)) (R:(q:F)≠0)
    (K:∀y∈U,y<3^(a+2) ∧ Exact 3 0 ((y:ℤ)-x) ∧ Chord.Near (2) d q z x y):
    U.card≤3^a:=by
  have B (y:ℕ) (Y:y∈U):∃b:ℕ,b<3^(a+2) ∧ (b:F)=q ∧ partner 3 (a+2) d b z x y ∧
      (3:ℤ)^(2)∣(b:ℤ)-q:=by
    obtain ⟨_,E,T⟩:=K y Y
    obtain ⟨b,M,V,A₁⟩:=Sector.extend E (BranchRay.one_digit rfl (T.trim (by omega:1≤2)))
      (by omega:0<a+2)
    exact ⟨b,M,V,⟨by rintro rfl;exact E.2 (by simp),A₁⟩,Sector.precise E T
      (BranchRay.trim A₁ (by omega))⟩
  choose! g P using B
  have A:3^a= ((range (3^(a+2))).filter (fun j:ℕ=>(↑(3:ℕ):ℤ)^(2)∣(j:ℤ)-q)).card:=by
    rw [Tree.residue_size (p:=3) (by omega:2≤a+2) q,show a+2-(2)=a by omega]
  rw [A]
  apply card_le_card_of_injOn g
  · intro y Y
    exact mem_filter.mpr ⟨mem_range.mpr (P y Y).1,(P y Y).2.2.2⟩
  intro y Y v V E
  have J:=Torus.Pencil.unique (d:=d) (t:=g y) H.free X (by rw [(P y Y).2.1];exact R)
  rw [←card_filter] at J
  apply card_le_one.mp J
  · exact mem_filter.mpr ⟨mem_range.mpr (K y Y).1,(P y Y).2.2.1⟩
  rw [E]
  exact mem_filter.mpr ⟨mem_range.mpr (K v V).1,(P v V).2.2.1⟩


theorem enough (H:Feasible 3 (m+2) n z) (I:l≠i) (R:(q:F)≠0)
    (X:x<3^(m+1)) (W:3^m<matrix f (m+1) l B) (d:ℕ):
    ∃w<3^(m+1),f (put l w)=B ∧ ¬fits 3 2 d q
      ((put i x:ℤ)-put l w) (z (put i x)-z (put l w)):=by
  by_contra! L
  apply W.not_ge
  unfold matrix groupSize
  rw [←card_image_of_injective _ (put_injective l)]
  apply capacity (d:=d) H (put_lt i X) R
  intro u U
  obtain ⟨y,Y,rfl⟩:=mem_image.mp U
  obtain ⟨Y,E⟩:=mem_filter.mp Y
  have K:=mem_range.mp Y
  refine ⟨put_lt l K,exact_edge I _ _,?_⟩
  simpa only [Chord.Near,fits,neg_sub,←mul_neg] using Int.ModEq.neg (L y K E)

end Torus.Pencil.Arbor.Depth.BranchRay.Floe
