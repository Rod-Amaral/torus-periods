import TorusFiveArborBranchRayFrostlineConclusion
import TorusFiveArborFibreStrict
namespace Torus.Pencil.Arbor.Depth.BranchRay.Firth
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


/-- Uniqueness in a single nonzero direction layer. -/
structure Beam (a d:ℕ) (z:ℕ→ℤ):Prop where
  lip:Lip 3 z
  unique:∀{q x y v:ℕ},x<3^a → (q:F)≠0 → y<3^a → v<3^a →
    partner 3 a d q z x y → partner 3 a d q z x v → y=v

theorem beam (H:Feasible 3 (m+k) n z) (P:∀y<3^m,Fibre.Flat 3 m k d z y):
    Beam m d z:=by
  refine ⟨H.lip,?_⟩
  intro q x y v X R Y V M W
  exact Fibre.pair H.free R X Y V M.1 W.1 (P _ Y) (P _ V) M.2 W.2

theorem Beam.at_most (H:Beam a d z) (X:x<3^a) (R:(q:F)≠0):
    (∑y∈range (3^a),if partner 3 a d q z x y then 1 else 0:ℕ)≤1:=by
  rw [←card_filter]
  apply card_le_one.mpr
  intro y Y v V
  obtain ⟨Y₁,Y₂⟩:=mem_filter.mp Y
  obtain ⟨V₁,V₂⟩:=mem_filter.mp V
  exact H.unique X R (mem_range.mp Y₁) (mem_range.mp V₁) Y₂ V₂

theorem Beam.cap (H:Beam (a+1) d z) (X:x<3^(a+1)) (R:r≠0):
    load (a+1) d r z x≤3^a:=by
  unfold load
  apply le_trans (sum_le_sum (fun y Y=>charged X (mem_range.mp Y) d r z))
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun t _=>H.at_most (q:=put r t) X (by rw [put_cast];exact R)))
  simp

theorem Beam.slots (H:Beam (a+2) d z) (X:x<3^(a+2)) (R:(q:F)≠0)
    (K:∀y∈U,y<3^(a+2) ∧ Exact 3 0 ((y:ℤ)-x) ∧ Chord.Near (a+1) d q z x y):
    U.card≤3:=by
  have B (y:ℕ) (Y:y∈U):∃b:ℕ,b<3^(a+2) ∧ (b:F)=q ∧ partner 3 (a+2) d b z x y ∧
      (3:ℤ)^(a+1)∣(b:ℤ)-q:=by
    obtain ⟨_,E,T⟩:=K y Y
    obtain ⟨b,M,V,A₁⟩:=Sector.extend E (BranchRay.one_digit rfl (T.trim (by omega:1≤a+1)))
      (by omega:0<a+2)
    exact ⟨b,M,V,⟨by rintro rfl;exact E.2 (by simp),A₁⟩,Sector.precise E T
      (BranchRay.trim A₁ (by omega))⟩
  choose! g P using B
  have A:3= ((range (3^(a+2))).filter (fun j:ℕ=>(↑(3:ℕ):ℤ)^(a+1)∣(j:ℤ)-q)).card:=by
    rw [Tree.residue_size (p:=3) (by omega:a+1≤a+2) q,show a+2-(a+1)=1 by omega,pow_one]
  rw [A]
  apply card_le_card_of_injOn g
  · intro y Y
    exact mem_filter.mpr ⟨mem_range.mpr (P y Y).1,(P y Y).2.2.2⟩
  intro y Y v V E
  have J:=H.at_most (q:=g y) X (by rw [(P y Y).2.1];exact R)
  rw [←card_filter] at J
  apply card_le_one.mp J
  · exact mem_filter.mpr ⟨mem_range.mpr (K y Y).1,(P y Y).2.2.1⟩
  rw [E]
  exact mem_filter.mpr ⟨mem_range.mpr (K v V).1,(P v V).2.2.1⟩



end Torus.Pencil.Arbor.Depth.BranchRay.Firth
