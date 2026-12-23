import TorusFiveArborRefractVolume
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

theorem compressed (J:a+2≤b) (D₁:d+1≤a+2)
    (H:Feasible 3 b n z) (T:Tint 3 b d z f)
    (G:∀u:F,Gain b (d+1) z f u) (X:x<3^(a+2)) (R:(q:F)≠0)
    (K:∀y∈U,y<3^(a+2) ∧ Exact 3 0 ((y:ℤ)-x) ∧ Chord.Near (a+1) d q z x y):
    U.card≤3:=by
  let L (y:ℕ):=(range (3^b)).filter (fun j:ℕ=>(↑(3:ℕ):ℤ)^(a+2)∣(j:ℤ)-y)
  have V (y:ℕ):(L y).card=3^(b-(a+2)):=Tree.residue_size J y
  have P:(U:Set ℕ).PairwiseDisjoint L:=by
    intro y Y v W D
    apply disjoint_left.mpr
    intro t S B
    apply D
    apply Nat.ModEq.eq_of_lt_of_lt _ (K y Y).1 (K v W).1
    rw [Nat.modEq_iff_dvd,Nat.cast_pow]
    have Q:=dvd_sub (mem_filter.mp S).2 (mem_filter.mp B).2
    rw [sub_sub_sub_cancel_left] at Q
    exact Q
  have E:3^(a+2)≤3^b:=Nat.pow_le_pow_right (by decide) J
  have A: (U.biUnion L).card≤3^(b-(a+1)):=by
    apply volume (d:=d) (by omega) (by omega) H (X.trans_le E) R
    intro t S
    obtain ⟨y,Y,W⟩:=mem_biUnion.mp S
    obtain ⟨Y₁,Y₂,Y₃⟩:=K y Y
    obtain ⟨Z,B⟩:=mem_filter.mp W
    have B₁:(3:ℤ)^(a+2)∣(t:ℤ)-y:=B
    have Z₁:=mem_range.mp Z
    refine ⟨Z₁,⟨by simp,?_⟩,Y₃.follow ?_⟩
    · intro I
      have M:=dvd_sub I ((pow_dvd_pow (3:ℤ) (by omega:0+1≤a+2)).trans B₁)
      rw [sub_sub_sub_cancel_left] at M
      exact Y₂.2 M
    have N:=(pow_dvd_pow (3:ℤ) (show a+1≤a+2 by omega)).trans B₁
    have W₁:=(T.diff (Y₁.trans_le E) Z₁).mpr (H.lip ((pow_dvd_pow _ D₁).trans B₁))
    apply Chord.Near.of_shared N
    exact gain_level H.lip (lower_gain (G (f y)) (Nat.le_succ d)) (Y₁.trans_le E) Z₁
      rfl W₁.symm (by omega) N
  rw [card_biUnion P,show b-(a+1)=b-(a+2)+1 by omega,pow_succ'] at A
  simp only [V,sum_const,smul_eq_mul] at A
  exact Nat.le_of_mul_le_mul_right A (by positivity)

end Torus.Pencil.Arbor.Depth.Refract
