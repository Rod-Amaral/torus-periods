import TorusFiveArborChordSlot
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

theorem diff_put (I:i≠l) (x y:ℕ):put i x≠put l y:=by
  intro E
  exact I (by simpa only [put_cast] using congrArg (fun x:ℕ=>(x:F)) E)

theorem exact_edge (I:i≠l) (x y:ℕ):Exact 3 0 ((put i x:ℤ)-put l y):=
  ⟨by simp,fun E=>I (same_put (a:=0) E)⟩

theorem crowd (H:Feasible 3 (a+2) n z) (G:∀u:F,Gain (a+2) (d+1) z f u)
    (I:i≠l) (J:i≠h) (K:l≠h) (R:(q:F)≠0)
    (X:Mark a (f ∘ put i) u 1 x) (Y:Mark a (f ∘ put l) v 1 y) (T:t<3^(a+1))
    (V:Near (a+1) d q z (put h t) (put i x))
    (W:Near (a+1) d q z (put h t) (put l y)):False:=by
  obtain ⟨b,B,Z,P⟩:=marked H.lip (G u) X q
  obtain ⟨c,C,M,S⟩:=marked H.lip (G v) Y q
  let L₁:Finset ℕ:={put i x,put i b,put l y,put l c}
  have U:=slots (U:=L₁) (d:=d) H (put_lt h T) R
  have E:L₁.card≤3:=by
    apply U
    intro w W₁
    simp only [L₁,mem_insert,mem_singleton] at W₁
    rcases W₁ with rfl|rfl|rfl|rfl
    · exact ⟨put_lt i X.1,exact_edge J _ _,V⟩
    · exact ⟨put_lt i B,exact_edge J _ _,V.follow P⟩
    · exact ⟨put_lt l Y.1,exact_edge K _ _,W⟩
    exact ⟨put_lt l C,exact_edge K _ _,W.follow S⟩
  have A:put i x≠put i b:=fun D=>Z (put_injective i D.symm)
  have D:put l y≠put l c:=fun D=>M (put_injective l D.symm)
  simp [L₁,A,D,diff_put I] at E

end Torus.Pencil.Arbor.Depth.Chord
