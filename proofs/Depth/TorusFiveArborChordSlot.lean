import TorusFiveArborChordGain
namespace Torus.Pencil.Arbor.Depth.Chord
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

theorem slots (H:Feasible 3 (a+2) n z) (X:x<3^(a+2)) (R:(q:F)≠0)
    (K:∀y∈U,y<3^(a+2) ∧ Exact 3 0 ((y:ℤ)-x) ∧ Near (a+1) d q z x y):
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
  have J:=Torus.Pencil.unique (d:=d) (t:=g y) H.free X (by rw [(P y Y).2.1];exact R)
  rw [←card_filter] at J
  apply card_le_one.mp J
  · exact mem_filter.mpr ⟨mem_range.mpr (K y Y).1,(P y Y).2.2.1⟩
  rw [E]
  exact mem_filter.mpr ⟨mem_range.mpr (K v V).1,(P v V).2.2.1⟩

theorem Near.of_shared (J:(3:ℤ)^a∣(y:ℤ)-x)
    (P:(3:ℤ)^(a+d)∣z y-z x):Near a d q z x y:=by
  rw [Near,Tree.fits,Int.modEq_iff_dvd]
  apply dvd_sub _ P
  rw [add_comm a d,pow_add,mul_assoc]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right J _)

theorem marked (L₁:Lip 3 z) (G:Gain (a+2) (d+1) z f u)
    (X:Mark a (f ∘ put i) u 1 x) (q:ℕ):
    ∃y<3^(a+1),y≠x ∧ Near (a+1) d q z (put i x) (put i y):=by
  obtain ⟨y,Y,U,J,K⟩:=X.2.2 rfl
  have V:(3:ℤ)^(a+1)∣(put i y:ℤ)-put i x:=by rw [pow_succ',dx];exact mul_dvd_mul_left _ K
  refine ⟨y,Y,J,Near.of_shared V ?_⟩
  exact gain_level L₁ (lower_gain G (Nat.le_succ d)) (put_lt i X.1) (put_lt i Y) X.2.1 U
    (by omega) V

end Torus.Pencil.Arbor.Depth.Chord
