import TorusFiveArborBranchRayMatrixRigid
namespace Torus.Pencil.Arbor.Depth.BranchRay.Matrix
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

def ray (f g:ℕ→F) (A r:F) (x:ℕ):Finset ℕ:=
  (range 9).filter fun y=>f y=A ∧ (y:F)≠x ∧ g y-g x=r*((y:F)-x)

theorem ray_load (T:Tint 3 2 2 z f) (X:x<3^2) (C:f x=A) (r:F):
    (ray f (tint 3 3 z) A r x).card≤load 2 3 r z x:=by
  calc
    _ = ∑_∈ray f (tint 3 3 z) A r x,1:=by simp
    _ ≤ ∑y∈ray f (tint 3 3 z) A r x,wt 2 3 r ((y:ℤ)-x) (z y-z x):=by
      apply sum_le_sum
      intro y Y
      obtain ⟨Y,L,N,P⟩:=mem_filter.mp Y
      have E:Exact 3 0 ((y:ℤ)-x):=by
        refine ⟨by simp,?_⟩
        rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
        simpa [eq_comm] using N
      have Q:matchAt 3 3 0 r ((y:ℤ)-x) (z y-z x):=by
        apply tint_match (d:=3) (j:=0) ((T.diff X (mem_range.mp Y)).mp (C.trans L.symm)) (by rw [pow_zero,one_mul])
        simpa using P
      rw [wt_exact _ _ (by decide:0<2) E,ite_eq_left Q]
      exact le_rfl
    _ ≤ _:=sum_le_sum_of_subset (filter_subset _ _)

structure Frame (f g:ℕ→F) (A r i c:F):Prop where
  sign:r≠0
  thick:groupSize 3 2 f A≤3*(setOf f A i).card
  max:∀j:F,(setOf f A j).card≤(setOf f A i).card
  tone:∀y∈setOf f A i,g y=c
  wall:∀x<9,f x=A →
    3*(ray f g A r x).card<groupSize 3 2 f A ∧
    3*(ray f g A (-r) x).card≤groupSize 3 2 f A

theorem Frame.joined (Z:Frame f g A r i B)
    (X:x<9) (C:f x=A) (V:g x≠B):
    (x:F)≠i ∧ g x-B=(-r)*((x:F)-i) ∧ (setOf f A i).card=(ray f g A (-r) x).card ∧
      groupSize 3 2 f A=3*(setOf f A i).card ∧ setOf f A i=ray f g A (-r) x:=by
  have E:(x:F)≠i:=by
    obtain ⟨j,u,U,rfl⟩:=breakdown (show x<3^2 from X)
    rw [put_cast]
    intro L
    subst j
    exact V (Z.tone _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_range.mpr U,C⟩,rfl⟩))
  have L (h:F) (Q:g x-B=h*((x:F)-i)):setOf f A i⊆ray f g A h x:=by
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
  exact ⟨E,Q,by omega,by omega,eq_of_subset_of_card_le (L _ Q) (by omega)⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Matrix
