import TorusFiveArborReserveTipNormalize
namespace Torus.Pencil.Arbor.Depth.Tip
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
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}
open Torus.Pencil.Arbor.Depth.Lens
open Torus.Pencil.Arbor.Depth.Reserve
variable {o h₀ j₀:ZMod 3}

def TipLight (z:ℕ→ℤ) (i j h:F) (x:ℕ) : Prop :=
  (∀r:F,r≠0→ outside 3 r z i j h x=0 ∧ outside 4 r z i j h x≤81) ∧
  82≤outside 4 1 z i j h x+outside 4 2 z i j h x

abbrev tip (z:ℕ→ℤ) (i l o:F) := child (child (child z i) l) o

theorem same_outside (L:Lip 3 z) (P:(3:ℤ)^d∣tip z i l o y-tip z i l o x)
    (r:F):outside d r z i l o x=outside d r z i l o y:=by
  have P₁:(3:ℤ)^d∣child (child z i) l (put o y)-child (child z i) l (put o x):=by
    rw [dy (Lip.sub (L.sub i) l)]
    exact dvd_mul_of_dvd_right P _
  have P₂:(3:ℤ)^d∣child z i (put l (put o y))-child z i (put l (put o x)):=by
    rw [dy (L.sub i)]
    exact dvd_mul_of_dvd_right P₁ _
  unfold tip at P
  rw [outside,outside,identical_cross L P₂,identical_cross (L.sub i) P₁,
    identical_cross (Lip.sub (L.sub i) l) P]

theorem outside_eq (L:Lip 3 z) (d x:ℕ) (r i l o:F):
    load 6 d r z (put i (put l (put o x))) =
    outside d r z i l o x + 27*load 3 d r (tip z i l o) x:=by
  rw [load_step L,load_step (L.sub i),load_step (Lip.sub (L.sub i) l)]
  unfold tip outside
  ring

theorem full_sign (H:Feasible 3 3 n z) (Q:¬Quiet 3 3 z) (R:r≠0):
    ∃x<27,load 3 0 r z x=9:=by
  by_contra! h
  apply Q
  apply spare H.lip (limited H.free) R
  intro x X
  exact lt_of_le_of_ne (load_any H.free X R) (h x X)

end Torus.Pencil.Arbor.Depth.Tip
