import TorusFiveArborChordCrowd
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

def rays (a:ℕ) (r:F):Finset ℕ:=(range (3^(a+1))).filter fun j:ℕ=>(j:F)=r

theorem rays_card (a:ℕ) (r:F):(rays a r).card=3^a:=by
  have E:rays a r=(range (3^(a+1))).filter
      (fun j:ℕ=>(↑(3:ℕ):ℤ)^1∣(j:ℤ)-r.val):=by
    apply filter_congr
    intro j _
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simp [eq_comm]
  rw [E,Tree.residue_size (by omega:1≤a+1),Nat.add_sub_cancel]

theorem project (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (G:Gain (a+2) (d+1) z f v) (I:i≠l) (R:r≠0) (E:v-u=r*(l-i))
    (X:Mark a (f ∘ put i) u s x) (B:Quorum.Pack a (f ∘ put l) v j N):
    ∃V:Finset ℕ,V⊆rays a r ∧ V.card=N ∧ ∀q∈V,
      ∃y,Mark a (f ∘ put l) v j y ∧ Near (a+1) d q z (put i x) (put l y):=by
  obtain ⟨U,rfl,Y,J⟩:=B
  have L (y:ℕ) (M:y∈U):∃q:ℕ,q<3^(a+1) ∧ (q:F)=r ∧
      Near (a+1) d q z (put i x) (put l y):=by
    obtain ⟨W,K⟩:=Sector.aim T (Y y M).1 X.1 (Y y M).2.1 X.2.1 E I
    exact Sector.extend W K (by omega)
  choose! g P using L
  refine ⟨U.image g,?_,?_,?_⟩
  · intro q Q
    obtain ⟨y,M,rfl⟩:=mem_image.mp Q
    exact mem_filter.mpr ⟨mem_range.mpr (P y M).1,(P y M).2.1⟩
  · apply card_image_iff.mpr
    intro y M t O D
    have B₁:=P t O
    rw [←D] at B₁
    have B₂:=B₁.2.2.flip.follow (P y M).2.2
    exact J t O y M (one_less (B₂.tied H.lip G (put_lt l (Y t O).1) (put_lt l (Y y M).1)
      (Y t O).2.1 (Y y M).2.1 (by rw [(P y M).2.1];exact R) (by omega)))
  intro q Q
  obtain ⟨y,M,rfl⟩:=mem_image.mp Q
  exact ⟨y,Y y M,(P y M).2.2⟩

end Torus.Pencil.Arbor.Depth.Chord
