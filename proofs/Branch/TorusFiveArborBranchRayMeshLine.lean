import TorusFiveArborBranchRayMeshField
namespace Torus.Pencil.Arbor.Depth.BranchRay.Mesh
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

def strip (z:ℕ→ℤ) (f:ℕ→F) (A i u:F):Finset ℕ:=(field z f A i u).image (put i)

theorem strip_size (z:ℕ→ℤ) (f:ℕ→F) (A i u:F):
    (strip z f A i u).card=cells z f A i u:=card_image_of_injective _ (put_injective i)

theorem info (Y:y∈strip z f A i U₀):
    y<3^4 ∧ f y=A ∧ tint 3 4 z y=U₀ ∧ (y:F)=i:=by
  obtain ⟨u,T,rfl⟩:=mem_image.mp Y
  obtain ⟨L,P,Q⟩:=mem_filter.mp T
  exact ⟨put_lt i (mem_range.mp L),P,Q,put_cast _ _⟩

theorem disjoint (z:ℕ→ℤ) (f:ℕ→F) (A u v:F) (N:h≠i):
    Disjoint (strip z f A h u) (strip z f A i v):=by
  apply disjoint_left.mpr
  intro w W Y
  exact N ((info W).2.2.2.symm.trans (info Y).2.2.2)

theorem linear (G:Node 3 z f A B) (R:r≠0) (v:F→F)
    (C:∀j:F,v j=v 0+r*j):
    (univ.biUnion fun j:F=>strip z f A j (v j)).card≤27:=by
  let S:=univ.biUnion fun j:F=>strip z f A j (v j)
  have K (x:ℕ) (X:x∈S):x<3^4 ∧ f x=A ∧ tint 3 4 z x=v 0+r*x:=by
    obtain ⟨j,_,J⟩:=mem_biUnion.mp X
    obtain ⟨W,P,Q,T⟩:=info J
    exact ⟨W,P,by rw [T,Q,C j]⟩
  by_cases P:S.Nonempty
  · obtain ⟨u,U⟩:=P
    obtain ⟨X,Y,Z⟩:=K u U
    apply G.shield 4 (by decide) (by decide) r R _ X Y 0 (by decide) S
      (fun w W=>mem_range.mpr (K w W).1)
    intro w W
    obtain ⟨V,L,J⟩:=K w W
    refine ⟨by simp,?_⟩
    apply tint_match (d:=4) (j:=0) ((G.tint.diff X V).mp (Y.trans L.symm)) (by rw [pow_zero,one_mul])
    simp only [zero_add,J,Z,Int.cast_sub,Int.cast_natCast]
    ring
  change S.card≤27
  rw [not_nonempty_iff_eq_empty.mp P];decide

theorem line (G:Node 3 z f A B) (N:h≠i) (L:o≠i) (J:h≠o)
    (K:U₀≠V) (P:W≠V) (Q:U₀≠W):
    cells z f A i V+cells z f A h U₀+cells z f A o W≤27:=by
  let r:=(U₀-V)/(h-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr K) (sub_ne_zero.mpr N)
  have E:U₀-V=r*(h-i):=(div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm
  have B₁:∀a b c:F,a≠c → b≠c → a≠b → b-c= -(a-c):=by decide
  have E₁:W-V=r*(o-i):=by rw [B₁ _ _ _ K P Q,B₁ _ _ _ N L J,E,mul_neg]
  let v:F→F:=fun j=>V+r*(j-i)
  have T:=linear G R v (by intro j;unfold v;ring)
  rw [card_biUnion (by intro j _ k _ N;exact disjoint _ _ _ _ _ N)] at T
  simp only [strip_size] at T
  let H (j:F):=cells z f A j (v j)
  have T₁:H i+H h+H o≤27:=by
    rw [add_comm _ (H o),←sum_pair N.symm,←sum_insert (by simp [J.symm,L]:o∉({i,h}:Finset F))]
    exact (sum_le_sum_of_subset (subset_univ _)).trans T
  simp only [H,v,sub_self,mul_zero,add_zero,←E,←E₁,add_sub_cancel] at T₁
  exact T₁
end Torus.Pencil.Arbor.Depth.BranchRay.Mesh
