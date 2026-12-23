import TorusFiveArborRiftEvery
namespace Torus.Pencil.Arbor.Depth.Refract
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Quorum
variable {L:F→Quorum.Poll} {D:Quorum.Poll} {c g₁ g₂:ℕ} {U V:Finset ℕ} {o₁ o₂:ℕ}
open Torus.Pencil.Arbor.Depth.Chord Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Rift
variable {a₀:ℕ}

theorem volume (P:0<j) (J:j≤a) (H:Feasible 3 a n z) (X:x<3^a) (R:(q:F)≠0)
    (K:∀y∈U,y<3^a ∧ Exact 3 0 ((y:ℤ)-x) ∧ Chord.Near j d q z x y):
    U.card≤3^(a-j):=by
  have B (y:ℕ) (Y:y∈U):∃b:ℕ,b<3^a ∧ (b:F)=q ∧ partner 3 a d b z x y ∧
      (3:ℤ)^j∣(b:ℤ)-q:=by
    obtain ⟨_,E,T⟩:=K y Y
    obtain ⟨b,M,V,A₁⟩:=Sector.extend E (BranchRay.one_digit rfl (T.trim (by omega:1≤j)))
      (by omega:0<a)
    exact ⟨b,M,V,⟨by rintro rfl;exact E.2 (by simp),A₁⟩,Sector.precise E T
      (BranchRay.trim A₁ (by omega))⟩
  choose! g P using B
  have A:3^(a-j)= ((range (3^a)).filter (fun t:ℕ=>(↑(3:ℕ):ℤ)^j∣(t:ℤ)-q)).card:=by
    rw [Tree.residue_size (p:=3) J q]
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

end Torus.Pencil.Arbor.Depth.Refract
