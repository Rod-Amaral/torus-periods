import TorusFiveArborBranchRayZebraChange
namespace Torus.Pencil.Arbor.Depth.BranchRay.Zebra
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
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay.Route

def pocket (m:ℕ) (g:ℕ→F) (u j:F):Finset ℕ:=((range (3^m)).filter fun y=>g (put j y)=u).image (put j)

theorem pocket_size (g:ℕ→F) (u j:F):(pocket m g u j).card=matrix g m j u:=
  card_image_of_injective _ (put_injective j)

theorem pocket_info (K:y∈pocket m g U₀ e):y<3^(m+1) ∧ g y=U₀ ∧ (y:F)=e:=by
  obtain ⟨w,W,rfl⟩:=mem_image.mp K
  obtain ⟨Y,C⟩:=mem_filter.mp W
  exact ⟨put_lt e (mem_range.mp Y),C,put_cast _ _⟩

def track (m:ℕ) (f g:ℕ→F) (A r:F) (x:ℕ):Finset ℕ:=
  (range (3^(m+1))).filter fun y=>f y=A ∧ (y:F)≠x ∧ g y-g x=r*((y:F)-x)

theorem track_load (T:Tint 3 (m+1) d z f) (X:x<3^(m+1)) (C:f x=A) (r:F):
    (track m f (tint 3 (d+1) z) A r x).card≤load (m+1) (d+1) r z x:=by
  calc
    _ = ∑_∈track m f (tint 3 (d+1) z) A r x,1:=by simp
    _ ≤ ∑y∈track m f (tint 3 (d+1) z) A r x,wt (m+1) (d+1) r ((y:ℤ)-x) (z y-z x):=by
      apply sum_le_sum
      intro y Y
      obtain ⟨Y,L,N,P⟩:=mem_filter.mp Y
      have E:Exact 3 0 ((y:ℤ)-x):=by
        refine ⟨by simp,?_⟩
        rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
        simpa [eq_comm] using N
      have Q:matchAt 3 (d+1) 0 r ((y:ℤ)-x) (z y-z x):=by
        apply tint_match (d:=d+1) (j:=0) (by rw [zero_add];exact ((T.diff X (mem_range.mp Y)).mp (C.trans L.symm))) (by rw [pow_zero,one_mul])
        simpa using P
      rw [wt_exact _ _ (by omega:0<m+1) E,ite_eq_left Q]
      exact le_rfl
    _ ≤ _:=sum_le_sum_of_subset (filter_subset _ _)

structure Panel (m:ℕ) (f g:ℕ→F) (A r i c:F):Prop where
  sign:r≠0
  thick:groupSize 3 (m+1) f A≤3*(pocket m f A i).card
  max:∀j:F,(pocket m f A j).card≤(pocket m f A i).card
  tone:∀y∈pocket m f A i,g y=c
  wall:∀x<3^(m+1),f x=A →
    3*(track m f g A r x).card<groupSize 3 (m+1) f A ∧
    3*(track m f g A (-r) x).card≤groupSize 3 (m+1) f A

theorem Panel.joined (Z:Panel m f g A r i B)
    (X:x<3^(m+1)) (C:f x=A) (V:g x≠B):
    (x:F)≠i ∧ g x-B=(-r)*((x:F)-i) ∧ (pocket m f A i).card=(track m f g A (-r) x).card ∧
      groupSize 3 (m+1) f A=3*(pocket m f A i).card ∧ pocket m f A i=track m f g A (-r) x:=by
  have E:(x:F)≠i:=by
    obtain ⟨j,u,U,rfl⟩:=breakdown (show x<3^(m+1) from X)
    rw [put_cast]
    intro L
    subst j
    exact V (Z.tone _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_range.mpr U,C⟩,rfl⟩))
  have L (h:F) (Q:g x-B=h*((x:F)-i)):pocket m f A i⊆track m f g A h x:=by
    intro w W
    obtain ⟨Y,D,P⟩:=pocket_info W
    refine mem_filter.mpr ⟨mem_range.mpr Y,D,by rw [P];exact E.symm,?_⟩
    rw [Z.tone _ W,P];linear_combination -Q
  obtain ⟨U,J⟩:=Z.wall _ X C
  have K:=Z.thick
  rcases (show ∀a b r:F,a≠0 → b≠0 → r≠0 → a=r*b ∨ a=(-r)*b by decide)
    _ _ r (sub_ne_zero.mpr V) (sub_ne_zero.mpr E) Z.sign with Q|Q
  · have :=card_le_card (L _ Q);omega
  have :=card_le_card (L _ Q)
  exact ⟨E,Q,by omega,by omega,eq_of_subset_of_card_le (L _ Q) (by omega)⟩

theorem Panel.agree (Z:Panel m f g A r i B)
    (X:x<3^(m+1)) (C:f x=A):g x=B:=by
  by_contra V
  obtain ⟨N,L,_,Q,T⟩:=Z.joined X C V
  have E:∀j i:F,j≠i → ∃h:F,h≠i ∧ h≠j ∧ i-j=j-h:=by decide
  obtain ⟨h,H,J,P⟩:=E _ _ N
  have K:(pocket m f A h).card=(pocket m f A i).card:=by
    simp only [pocket_size] at Q ⊢
    have D:=Z.max (h+1)
    have D₁:=Z.max (h-1)
    have D₂:=Z.max h
    simp only [pocket_size] at D D₁ D₂
    unfold matrix at *
    rw [row_sum (i:=h) m f A (by decide:(0:F)≠1)] at Q
    omega
  have R:pocket m f A h⊆track m f g A r x:=by
    intro w W
    obtain ⟨Y,D,U⟩:=pocket_info W
    have U₁:g w=B:=by
      by_contra! L₁
      obtain ⟨_,L₂,_⟩:=Z.joined Y D L₁
      have W₁:w∈track m f g A (-r) x:=by
        refine mem_filter.mpr ⟨mem_range.mpr Y,D,by rw [U];exact J,?_⟩
        linear_combination L₂-L
      rw [←T] at W₁
      exact H (U.symm.trans (pocket_info W₁).2.2)
    refine mem_filter.mpr ⟨mem_range.mpr Y,D,by rw [U];exact J,?_⟩
    rw [U₁,U];linear_combination -L-r*P
  have :=card_le_card R
  have :=(Z.wall _ X C).1
  omega
end Torus.Pencil.Arbor.Depth.BranchRay.Zebra
