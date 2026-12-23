import TorusFiveArborBranchRayPeakTable
namespace Torus.Pencil.Arbor.Depth.BranchRay.Peak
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
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim


theorem tone (H:Lip 3 z) (P:PartialPrefix 3 1 3 (child z i) (f ∘ put i) A)
    (X:x∈Matrix.setOf f A i) (Y:y∈Matrix.setOf f A i):
    tint 3 3 z y=tint 3 3 z x:=by
  obtain ⟨u,U,rfl⟩:=mem_image.mp X
  obtain ⟨v,V,rfl⟩:=mem_image.mp Y
  obtain ⟨U,C⟩:=mem_filter.mp U
  obtain ⟨V,D⟩:=mem_filter.mp V
  have K:(3:ℤ)^4∣z (put i v)-z (put i u):=by
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ (P u (mem_range.mp U) C v (mem_range.mp V) D)
  exact z_tint ((pow_dvd_pow _ (by decide:3≤4)).trans K) K

theorem limit (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (R:r≠0) (X:x<3^m) (C:f (put i x)=A):
    Matrix.rays (matrix f m) i A r+3*load m d r (child z i) x≤3^m:=by
  have K:=load_any (d:=d) H.free (put_lt i X) R
  rw [load_step H.lip] at K
  exact (Nat.add_le_add_right (cross_two T X C r) _).trans K

def Strong (M:F→F→ℕ) (i A r:F):Prop:=
  4≤Matrix.rays M i A r ∧ (4≤Matrix.rays M i A (-r) ∨ (0<Matrix.rays M i A (-r) ∧ M i A=6))

theorem Basin.tone (G:Basin z g) (M:Mixed g) (D:4≤matrix g 2 i A)
    (R:r≠0) (E:Strong (matrix g 2) i A r):
    PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
  obtain ⟨j,J,V⟩:=(G.table M i).2.2 _ D
  let c:=tint 3 3 (child z i)
  have H:=G.good.restrict i
  have T:=G.color.down G.good.lip i
  have S:=pair_rise H T V
  have K:0<(Matrix.setOf (g ∘ put i) A j).card:=by rw [Matrix.size,J];decide
  obtain ⟨u,U⟩:=card_pos.mp K
  have Z:Matrix.Frame (g ∘ put i) c A r j (c u):=by
    refine ⟨R,?_,?_,fun _ I=>Peak.tone H.lip S U I,?_⟩
    · rw [Matrix.size,J,row_sum (i:=j) 1 _ _ zero_ne_one]
      have L:∀h:F,groupSize 3 1 ((g ∘ put i) ∘ put h) A≤2:=fun h=>(G.table M i).2.1 _ _
      have :=L j;have :=L (j+1);have :=L (j-1);omega
    · intro k;rw [Matrix.size,Matrix.size,J];exact (G.table M i).2.1 _ _
    intro x X C
    have Q:=limit G.good G.color R (i:=i) X C
    have P:=limit G.good G.color (neg_ne_zero.mpr R) (i:=i) X C
    have L:=(ray_load T X C r)
    have L':=(ray_load T X C (-r))
    change 3*(ray _ (tint 3 3 (child z i)) _ _ _).card<matrix g 2 i A ∧
      3*(ray _ (tint 3 3 (child z i)) _ _ _).card≤matrix g 2 i A
    rcases E with ⟨E,W|⟨W,F₁⟩⟩ <;> norm_num only [Nat.reducePow,Nat.reduceAdd] at Q P L L' <;> omega
  intro x X C y Y L
  exact equal_tint ((T.diff X Y).mp (C.trans L.symm)) ((Z.agree Y L).trans (Z.agree X C).symm)

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
