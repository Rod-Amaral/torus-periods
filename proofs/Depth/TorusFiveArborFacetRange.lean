import TorusFiveArborFacetMain
namespace Torus.Pencil.Arbor.Depth.Facet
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
open Torus.Pencil.Arbor.Depth.Refract Torus.Chain.Canopy.Jump Torus.Chain.Divide Torus.RowGraph
variable {B₁:Rift.Board}

theorem three_levels (R:a+3≤s) (J:s<a+6)
    (H:Feasible 3 (a+6) (2*(a+6)+2) z)
    (P:Prefix 3 (a+6) s z) (W:t<3^a):
    ∃x:ℕ,x<3^(a+6) ∧ ∃y:ℕ,y<3^(a+6) ∧ ∃j:ℕ,a≤j ∧ 0<j ∧ j<a+6 ∧
      (3:ℤ)^a∣(x:ℤ)-t ∧ (3:ℤ)^j∣(y:ℤ)-x ∧ (3:ℤ)^(s+1)∣z y-z x ∧
      ¬(3:ℤ)^(s+1+j)∣z y-z x:=by
  rcases (show s=a+3 ∨ s=a+4 ∨ s=a+5 by omega) with rfl|rfl|rfl
  · exact every3 H P W
  · exact Refract.every4 H P W
  exact Rift.every H P W

theorem height (R:a+3≤s) (J:s<a+6) (H:Feasible 3 (a+6) n z)
    (T:Tint 3 (a+6) s z f) (G:∀u:F,Gain (a+6) (s+1) z f u):2*(a+6)+3≤n:=by
  by_contra! L
  have P:Prefix 3 (a+6) s z:=by
    intro x X y Y
    have V:=Int.modEq_iff_dvd.mp (T x X y Y)
    exact (dvd_sub (dvd_mul_right _ ((↑(f y).val:ℤ)-(f x).val)) ((pow_dvd_pow _ (Nat.le_succ s)).trans V)
      |> fun q=>by simpa only [sub_sub_cancel] using q)
  obtain ⟨x,X,y,Y,j,_,_,V,_,E,A,B⟩:=three_levels R J (H.raise_height (by omega)) P
    (t:=0) (by positivity)
  have D:=(T.diff X Y).mpr A
  exact B (by rw [add_comm];exact gain_level H.lip (G (f x)) X Y rfl D.symm V E)

end Torus.Pencil.Arbor.Depth.Facet
