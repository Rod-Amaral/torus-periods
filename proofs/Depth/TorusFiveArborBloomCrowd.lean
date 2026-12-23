import TorusFiveArborBloomAdd
namespace Torus.Pencil.Arbor.Depth.Bloom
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
open Torus.Pencil.Arbor.Depth.Chord

theorem three (L₁:Lip 3 z) (G:Gain (a+2) (d+1) z f u)
    (X:Mark a (f ∘ put i) u 0 x) (Y:Mark a (f ∘ put i) u 0 y)
    (K:(3:ℤ)^a∣(y:ℤ)-x) (q:ℕ):Chord.Near (a+1) d q z (put i x) (put i y):=by
  have V:(3:ℤ)^(a+1)∣(put i y:ℤ)-put i x:=by rw [pow_succ',dx];exact mul_dvd_mul_left _ K
  exact Chord.Near.of_shared V (gain_level L₁ (lower_gain G (Nat.le_succ d))
    (put_lt i X.1) (put_lt i Y.1) X.2.1 Y.2.1 (by omega) V)

theorem crowd (H:Feasible 3 (a+2) n z) (G:Gain (a+2) (d+1) z f u)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:(q:F)≠0)
    (X:Mark a (f ∘ put i) u 0 x) (B:Mark a (f ∘ put i) u 0 b)
    (C:Mark a (f ∘ put i) u 0 c) (A:x≠b) (D:x≠c) (E:b≠c)
    (P:(3:ℤ)^a∣(b:ℤ)-x) (S:(3:ℤ)^a∣(c:ℤ)-x)
    (Y:y<3^(a+1)) (T:t<3^(a+1))
    (V:Chord.Near (a+1) d q z (put h t) (put i x))
    (W:Chord.Near (a+1) d q z (put h t) (put l y)):False:=by
  let L₁:Finset ℕ:={put i x,put i b,put i c,put l y}
  have U:=slots (U:=L₁) (d:=d) H (put_lt h T) R
  have M:L₁.card≤3:=by
    apply U
    intro w W₁
    simp only [L₁,mem_insert,mem_singleton] at W₁
    rcases W₁ with rfl|rfl|rfl|rfl
    · exact ⟨put_lt i X.1,exact_edge J _ _,V⟩
    · exact ⟨put_lt i B.1,exact_edge J _ _,V.follow (three H.lip G X B P q)⟩
    · exact ⟨put_lt i C.1,exact_edge J _ _,V.follow (three H.lip G X C S q)⟩
    exact ⟨put_lt l Y,exact_edge K _ _,W⟩
  simp [L₁,(put_injective i).ne A,(put_injective i).ne D,(put_injective i).ne E,diff_put I] at M

end Torus.Pencil.Arbor.Depth.Bloom
