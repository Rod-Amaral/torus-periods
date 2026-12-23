import TorusFiveArborRefractMatrix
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

theorem shorten (G:Gain b d z f u) (J:a≤b):Gain a d z f u:=by
  induction a generalizing b z f with
  | zero=>trivial
  | succ a ih=>
    cases b with
    | zero=>omega
    | succ b=>
      have R:=Nat.pow_le_pow_right (by decide:0<3) J
      exact ⟨fun _ X P _ Y Q=>G.share _ (X.trans_le R) P _ (Y.trans_le R) Q,
        fun i=>ih (G.down i) (by omega)⟩

theorem trim_tint (T:Tint 3 b d z f) (J:a≤b):Tint 3 a d z f:=
  fun _ X _ Y=>T _ (X.trans_le (Nat.pow_le_pow_right (by decide) J))
    _ (Y.trans_le (Nat.pow_le_pow_right (by decide) J))

theorem leaf (H:Lip 3 z) (T:Tint 3 (k+1) 0 z f) (i:F) (u:F):
    groupSize 3 k (f ∘ put i) u=3^k*groupSize 3 0 (f ∘ put i) u:=by
  have E (x:ℕ) (X:x<3^k):f (put i x)=f (put i 0):=by
    apply (T.diff (put_lt i X) (put_lt i (Nat.pow_pos (by decide:0<3)))).mpr
    apply H
    rw [dx,pow_one]
    exact dvd_mul_right _ _
  rw [groupSize,filter_congr (fun x X=>show (f ∘ put i) x=u ↔ f (put i 0)=u by
    simp only [Function.comp_apply,E x (mem_range.mp X)])]
  by_cases C:f (put i 0)=u <;> simp [groupSize,C,range_one,filter_singleton]

theorem scale (H:Lip 3 z) (T:Tint 3 (k+t+1) t z f) (u:F):
    groupSize 3 (k+t+1) f u=3^k*groupSize 3 (t+1) f u:=by
  induction t generalizing z f with
  | zero=>
    rw [Duet.sizes,Duet.sizes,mul_sum]
    exact sum_congr rfl fun i _=>leaf H T i u
  | succ t ih=>
    rw [Duet.sizes,Duet.sizes,mul_sum]
    exact sum_congr rfl fun i _=>ih (H.sub i) (T.down H i)

end Torus.Pencil.Arbor.Depth.Refract
