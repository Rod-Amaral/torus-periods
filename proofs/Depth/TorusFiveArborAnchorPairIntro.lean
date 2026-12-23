import TorusFiveArborKeelOriginal
import TorusFiveArborGroupThree
namespace Torus.Pencil.Arbor.Depth.AnchorPair
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t m j q r e : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h ρ σ A B : F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
variable {c s t₀ r₀ e₀ L R C D G V W X Y Z : F}
open Torus.Chain.Canopy Torus.Chain.Canopy.Last
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Orders
variable {α β γ ξ η δ : F}

structure Place where
  row : F
  part : F
  tile : F
  deriving DecidableEq

namespace Place
def atX (u:Place) (x:ℕ) := put u.row (put u.part (put u.tile x))
def below (u:Place) (z:ℕ→ℤ) := child (child (child z u.row) u.part) u.tile
def atD (u:Place) (z:ℕ→ℤ) (d:ℕ) := tint 3 d z (u.atX 0)
def tone (u:Place) (z:ℕ→ℤ) := u.atD z 3
def next (u:Place) (z:ℕ→ℤ) := u.atD z 4
def last (u:Place) (z:ℕ→ℤ) := u.atD z 5
theorem bound (u:Place) (P:x<27) : u.atX x < 3^6 :=
  put_lt u.row (put_lt u.part (put_lt u.tile (show x<3^3 from P)))
theorem graph (u:Place) (H:Feasible 3 6 14 z) : Feasible 3 3 11 (u.below z) :=
  ((H.restrict u.row).restrict u.part).restrict u.tile
end Place

structure Pair (z:ℕ→ℤ) (i l:F) : Prop where
  H : Feasible 3 6 14 z
  diff : l≠i
  eq : Match 3 5 3 z i l
  quiet : Quiet 3 5 (child z i)
  other : Quiet 3 5 (child z l)

theorem Pair.flip (T:Pair z i l) : Pair z l i := by
  refine ⟨T.H,T.diff.symm,?_,T.other,T.quiet⟩
  intro x P y Q
  rw [←neg_sub,dvd_neg]
  exact T.eq _ Q _ P

theorem initial (H:Feasible 3 6 14 z) (M:Active (root 3 z)) (N:l≠i)
    (E:root 3 z l=root 3 z i) : Pair z i l := by
  exact ⟨H,N,equal_prefix (a:=4) (c:=2) (b:=2) (by decide) H M N E (by decide)
    (fun _ A _=>Torus.Pencil.Fuse.Arbor.ternaryLower (by omega)),
    no_second H.lip H.free M i,no_second H.lip H.free M l⟩

end

end Torus.Pencil.Arbor.Depth.AnchorPair
