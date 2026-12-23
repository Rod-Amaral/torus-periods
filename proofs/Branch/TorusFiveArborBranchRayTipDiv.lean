import TorusFiveArborBranchRayTipPack
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tips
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
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.Tip
variable {J L H₀:ZMod 3}

theorem row_pack (G:World 3 2 14 3 z f A B) (i l h:F) (y:ℕ) (Y:y<3^3):
    (3:ℤ)^5∣z (vertex i l h y)-z (vertex i l h 0):=by
  unfold vertex
  rw [dy G.good.lip]
  exact dvd_mul_of_dvd_right (col_pack G i l h y Y) _

theorem mate_pack (G:World 3 2 14 3 z f A B) (i l h e:F) (y:ℕ) (Y:y<3^2):
    (3:ℤ)^5∣localz z i l (put h (put e y))-localz z i l (put h (put e 0)):=by
  have K:Lip 3 (localz z i l):=Lip.sub (G.down i).good.lip l
  rw [dy K,dy (K.sub h),show (3:ℤ)^5=3*(3*3^3) by decide]
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (tip_inner G i l h e 0 (by decide) y Y))

theorem row_dvd (G:World 3 2 14 3 z f A B) (i r:F) (x:ℕ):
    27∣cross 5 4 r z i x:=by
  apply Finset.dvd_sum
  intro o _
  rw [sum_digits]
  apply Finset.dvd_sum
  intro l _
  rw [sum_digits]
  apply Finset.dvd_sum
  intro h _
  exact pack (k:=3) i x r (put l ∘ put h) (row_pack G o l h)

theorem col_dvd (G:World 3 2 14 3 z f A B) (i l r:F) (x:ℕ):
    27∣cross 4 4 r (child z i) l x:=by
  apply Finset.dvd_sum
  intro o _
  rw [sum_digits]
  apply Finset.dvd_sum
  intro h _
  exact pack (k:=3) l x r (put h) (col_pack G i o h)

theorem mate_dvd (G:World 3 2 14 3 z f A B) (i l h r:F) (x:ℕ):
    9∣cross 3 4 r (localz z i l) h x:=by
  apply Finset.dvd_sum
  intro o _
  rw [sum_digits]
  apply Finset.dvd_sum
  intro e _
  exact pack (k:=2) h x r (put e) (mate_pack G i l o e)

theorem outside_dvd (G:World 3 2 14 3 z f A B) (i l h r:F) (x:ℕ):
    27∣Tip.outside 4 r z i l h x:=by
  have :=row_dvd G i r (put l (put h x))
  have :=col_dvd G i l r (put h x)
  have :=mate_dvd G i l h r x
  unfold localz at this
  unfold Tip.outside
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
