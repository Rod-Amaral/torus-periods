import TorusFiveArborBranchRayPeakChart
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

structure Panel5 (f g:ℕ→F) (A r i c:F):Prop where
  sign:r≠0
  thick:(Matrix.setOf f A i).card=2
  total:groupSize 3 2 f A=5
  max:∀j:F,(Matrix.setOf f A j).card≤(Matrix.setOf f A i).card
  tone:∀y∈Matrix.setOf f A i,g y=c
  wall:∀x<9,f x=A →
    (ray f g A r x).card=0 ∧
    (ray f g A (-r) x).card≤2

theorem Panel5.joined (Z:Panel5 f g A r i B)
    (X:x<9) (C:f x=A) (V:g x≠B):
    (x:F)≠i ∧ g x-B=(-r)*((x:F)-i) ∧ (Matrix.setOf f A i).card=(ray f g A (-r) x).card ∧
      groupSize 3 2 f A=5 ∧ Matrix.setOf f A i=ray f g A (-r) x:=by
  have E:(x:F)≠i:=by
    obtain ⟨j,u,U,rfl⟩:=breakdown (show x<3^2 from X)
    rw [put_cast]
    intro L
    subst j
    exact V (Z.tone _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_range.mpr U,C⟩,rfl⟩))
  have L (h:F) (Q:g x-B=h*((x:F)-i)):Matrix.setOf f A i⊆ray f g A h x:=by
    intro w W
    obtain ⟨Y,D,P⟩:=set_info W
    refine mem_filter.mpr ⟨mem_range.mpr Y,D,by rw [P];exact E.symm,?_⟩
    rw [Z.tone _ W,P];linear_combination -Q
  obtain ⟨U,J⟩:=Z.wall _ X C
  have K:=Z.thick
  rcases (show ∀a b r:F,a≠0 → b≠0 → r≠0 → a=r*b ∨ a=(-r)*b by decide)
    _ _ r (sub_ne_zero.mpr V) (sub_ne_zero.mpr E) Z.sign with Q|Q
  · have :=card_le_card (L _ Q);omega
  have :=card_le_card (L _ Q)
  exact ⟨E,Q,by omega,Z.total,eq_of_subset_of_card_le (L _ Q) (by omega)⟩

theorem Panel5.agree (Z:Panel5 f g A r i B)
    (X:x<9) (C:f x=A):g x=B:=by
  by_contra V
  obtain ⟨N,L,_,Q,T⟩:=Z.joined X C V
  have E:∀j i:F,j≠i → ∃h:F,h≠i ∧ h≠j ∧ i-j=j-h:=by decide
  obtain ⟨h,H,J,P⟩:=E _ _ N
  have K:0<(Matrix.setOf f A h).card:=by
    have B₁:=Z.thick
    simp only [Matrix.size] at Q ⊢
    have D:=Z.max (h+1)
    have D₁:=Z.max (h-1)
    have D₂:=Z.max h
    simp only [Matrix.size] at D D₁ D₂ B₁
    unfold matrix at *
    rw [row_sum (i:=h) 1 f A (by decide:(0:F)≠1)] at Q
    omega
  have R:Matrix.setOf f A h⊆ray f g A r x:=by
    intro w W
    obtain ⟨Y,D,U⟩:=set_info W
    have U₁:g w=B:=by
      by_contra! L₁
      obtain ⟨_,L₂,_⟩:=Z.joined Y D L₁
      have W₁:w∈ray f g A (-r) x:=by
        refine mem_filter.mpr ⟨mem_range.mpr Y,D,by rw [U];exact J,?_⟩
        linear_combination L₂-L
      rw [←T] at W₁
      exact H (U.symm.trans (set_info W₁).2.2)
    refine mem_filter.mpr ⟨mem_range.mpr Y,D,by rw [U];exact J,?_⟩
    rw [U₁,U];linear_combination -L-r*P
  have :=card_le_card R
  have :=(Z.wall _ X C).1
  omega

theorem Basin.gate_tone (G:Basin z g) (M:Mixed g)
    (R:r≠0) (E:Gate (matrix g 2) i A r):
    PartialPrefix 3 2 4 (child z i) (g ∘ put i) A:=by
  obtain ⟨P,Q,D⟩:=E
  obtain ⟨j,J,V⟩:=(G.table M i).2.2 A (by omega)
  let c:=tint 3 3 (child z i)
  have H:=G.good.restrict i
  have T:=G.color.down G.good.lip i
  have S:=pair_rise H T V
  have K:0<(Matrix.setOf (g ∘ put i) A j).card:=by rw [Matrix.size,J];decide
  obtain ⟨u,U⟩:=card_pos.mp K
  have Z:Panel5 (g ∘ put i) c A r j (c u):=by
    refine ⟨R,by rw [Matrix.size,J],D,?_,fun _ I=>Peak.tone H.lip S U I,?_⟩
    · intro k;rw [Matrix.size,Matrix.size,J];exact (G.table M i).2.1 _ _
    intro x X C
    have B₁:=limit G.good G.color R (i:=i) X C
    have B₂:=limit G.good G.color (neg_ne_zero.mpr R) (i:=i) X C
    have L:=ray_load T X C r
    have L':=ray_load T X C (-r)
    unfold c
    norm_num only [Nat.reducePow,Nat.reduceAdd] at B₁ B₂ L L'
    omega
  intro x X C y Y L
  exact equal_tint ((T.diff X Y).mp (C.trans L.symm)) ((Z.agree Y L).trans (Z.agree X C).symm)

end Torus.Pencil.Arbor.Depth.BranchRay.Peak
