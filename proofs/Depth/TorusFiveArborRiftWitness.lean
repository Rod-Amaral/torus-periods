import TorusFiveArborRiftMain
namespace Torus.Pencil.Arbor.Depth.Rift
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
open Torus.Pencil.Arbor.Depth.Bloom Torus.Pencil.Arbor.Depth.Quota
variable {B₁:Board}

theorem to_gain (L₁:Lip 3 z)
    (Q:∀x<3^a,f x=u→∀y<3^a,f y=u→∀j<a,(3:ℤ)^j∣(y:ℤ)-x→(3:ℤ)^(d+j)∣z y-z x):
    Gain a d z f u:=by
  induction a generalizing f z with
  | zero=>trivial
  | succ a ih=>
    refine ⟨fun _ X P _ Y V=>Q _ X P _ Y V 0 (by omega) (by simp),?_⟩
    intro i
    apply ih (Lip.sub L₁ i)
    intro x X P y Y V j J E
    have B:(3:ℤ)^(j+1)∣(put i y:ℤ)-put i x:=by rw [dx,pow_succ'];exact mul_dvd_mul_left _ E
    have W:=Q _ (put_lt i X) P _ (put_lt i Y) V (j+1) (by omega) B
    rw [dy L₁,←add_assoc,pow_succ'] at W
    exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp W

theorem witness (H:Feasible 3 6 14 z) (P:Prefix 3 6 5 z):
    ∃x:ℕ,x<729 ∧ ∃y:ℕ,y<729 ∧ ∃j:ℕ,0<j ∧ j≤5 ∧ (3:ℤ)^j∣(y:ℤ)-x ∧
      (3:ℤ)^6∣z y-z x ∧ ¬(3:ℤ)^(6+j)∣z y-z x:=by
  obtain ⟨f,T⟩:=P.tint
  by_contra! R
  apply no_gain H T
  intro u
  apply to_gain H.lip
  intro x X A y Y B j J V
  have E:=(T.diff X Y).mp (A.trans B.symm)
  by_cases K:j=0
  · subst j
    exact E
  exact R x X y Y j (by omega) (by omega) V E

end Torus.Pencil.Arbor.Depth.Rift
