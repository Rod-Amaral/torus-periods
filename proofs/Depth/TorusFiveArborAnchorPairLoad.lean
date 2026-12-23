import TorusFiveArborAnchorPairNotes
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

variable {u v w : Place}

def rate (z:ℕ→ℤ) (d:ℕ) (r:F) (u:Place) (x:ℕ) (v:Place) :=
  ∑ y ∈ range 27, wt 6 d r ((v.atX y:ℤ)-u.atX x) (z (v.atX y)-z (u.atX x))

def total (W:Place→ℕ) := ∑i:F,∑l:F,∑h:F,W ⟨i,l,h⟩

theorem limit (H:Feasible 3 6 14 z) (u:Place) (P:x<27) (N:ρ≠0) (d:ℕ) :
    total (rate z d ρ u x) ≤ 243 := by
  have B:=load_any (a:=5) (d:=d) H.free (u.bound P) N
  unfold load at B
  simp_rw [sum_digits 3 5,sum_digits 3 4,sum_digits 3 3] at B
  exact B

theorem inner (H:Feasible 3 6 14 z) (u:Place) (x d:ℕ) (ρ:F) :
    rate z d ρ u x u = 27*load 3 d ρ (u.below z) x := by
  unfold rate load
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  unfold Place.atX Place.below
  rw [dy H.lip,dx,wt_step,dy (Lip.sub H.lip _),dx,wt_step,
    dy (Lip.sub (Lip.sub H.lip _) _),dx,wt_step]
  ring

theorem sum_all (W:Place→ℕ) :
    total W = ∑t ∈ (univ : Finset (F × F × F)), W ⟨t.1,t.2.1,t.2.2⟩ := by
  simp only [←univ_product_univ,sum_product,total]

theorem two (W:Place→ℕ) (N:u≠v) : W u + W v ≤ total W := by
  rw [sum_all]
  let T:=fun t:F × F × F=>W ⟨t.1,t.2.1,t.2.2⟩
  let a₀:=(u.row,u.part,u.tile)
  let a₁:=(v.row,v.part,v.tile)
  have D:a₀≠a₁:=by
    intro E
    apply N
    exact congrArg (fun t:F × F × F=>Place.mk t.1 t.2.1 t.2.2) E
  have A:=sum_le_sum_of_subset (f:=T) (subset_univ ({a₀,a₁}:Finset (F × F × F)))
  rw [sum_pair D] at A
  exact A

end

end Torus.Pencil.Arbor.Depth.AnchorPair
