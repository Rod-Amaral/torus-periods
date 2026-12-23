import TorusFiveArborBranchRayFernResound
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last


theorem matched_load (H:Feasible 3 (m+1) n z) (T:Tint 3 (m+1) d z f)
    (I:i≠l) (J:i≠h) (K:l≠h) (Y:B≠A)
    (P:0<matrix f m l B) (M:0<matrix f m h B)
    (R:r≠0) (X:x<3^m) (C:f (put i x)=A):3*load m d r (child z i) x<3^m:=by
  have E:=Peak.limit H T (i:=i) R X C
  rw [rays_ext _ I J K] at E
  rcases choices I J K Y.symm R with W|⟨_,_,W⟩ <;>rw [W] at E <;>omega

theorem traces (T:PartialPrefix 3 (m+1) d z f A) (X:x<3^(m+1)) (C:f x=A) (r:F):
    (track m f (tint 3 d z) A r x).card≤load (m+1) d r z x:=by
  calc
    _ = ∑_∈track m f (tint 3 d z) A r x,1:=by simp
    _ ≤ ∑y∈track m f (tint 3 d z) A r x,wt (m+1) d r ((y:ℤ)-x) (z y-z x):=by
      apply sum_le_sum
      intro y Y
      obtain ⟨Y,L,N,P⟩:=mem_filter.mp Y
      have E:Exact 3 0 ((y:ℤ)-x):=by
        refine ⟨by simp,?_⟩
        rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
        simpa [eq_comm] using N
      have Q:matchAt 3 d 0 r ((y:ℤ)-x) (z y-z x):=by
        apply tint_match (d:=d) (j:=0) (by rw [zero_add];exact T _ X C _ (mem_range.mp Y) L) (by rw [pow_zero,one_mul])
        simpa using P
      rw [wt_exact _ _ (by omega:0<m+1) E,ite_eq_left Q]
      exact le_rfl
    _ ≤ _:=sum_le_sum_of_subset (filter_subset _ _)

theorem stripe_cost (T:PartialPrefix 3 (m+1) d z f A) (X:x<3^m)
    (Q:f (put i x)=A) (Y:tint 3 d z (put i x)=B) (r:F):
    Matrix.rays (stripe m f (tint 3 d z) A) i B r≤load (m+1) d r z (put i x):=by
  let g:=tint 3 d z
  have P (l:F) (I:l≠i):band m f g A l (B+r*(l-i))⊆track m f g A r (put i x):=by
    intro w W
    obtain ⟨L,V⟩:=mem_filter.mp W
    obtain ⟨U,C,E⟩:=pocket_info L
    refine mem_filter.mpr ⟨mem_range.mpr U,C,by rw [E,put_cast];exact I,?_⟩
    rw [E,put_cast,V,show g (put i x)=B from Y];ring
  have I:i≠i+1:=by simp
  have J:i≠i-1:=Ne.symm (by simp)
  have K:i+1≠i-1:=(show ∀i:F,i+1≠i-1 by decide) _
  apply le_trans _ (traces T (put_lt i X) Q r)
  rw [rays_ext _ I J K,stripe,stripe,←card_union_of_disjoint]
  · exact card_le_card (union_subset (P _ I.symm) (P _ J.symm))
  apply disjoint_left.mpr
  intro u U V
  exact K ((pocket_info (mem_filter.mp U).1).2.2.symm.trans (pocket_info (mem_filter.mp V).1).2.2)

theorem fullstripe (P:∀y∈pocket m f A i,g y=B):
    stripe m f g A i B=matrix f m i A:=by
  rw [stripe,band,filter_eq_self.mpr P,pocket_size]

theorem stripe_eq (P:stripe m f g A i B=matrix f m i A) (X:x<3^m)
    (C:f (put i x)=A):g (put i x)=B:=by
  have E:band m f g A i B=pocket m f A i:=eq_of_subset_of_card_le
    (filter_subset _ _) (by rw [pocket_size];exact P.ge)
  have L:put i x∈pocket m f A i:=mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr X,C⟩,rfl⟩
  rw [←E] at L
  exact (mem_filter.mp L).2

theorem stripe_whole (H:Lip 3 z)
    (P:PartialPrefix 3 m d (child z i) (f ∘ put i) A) (N:0<matrix f m i A):
    ∃B:F,stripe m f (tint 3 d z) A i B=matrix f m i A:=by
  unfold matrix at N
  obtain ⟨x,X⟩:=card_pos.mp N
  obtain ⟨Y,C⟩:=mem_filter.mp X
  refine ⟨tint 3 d z (put i x),fullstripe ?_⟩
  intro w W
  obtain ⟨y,Y₁,rfl⟩:=mem_image.mp W
  obtain ⟨U,D⟩:=mem_filter.mp Y₁
  have K:(3:ℤ)^(d+1)∣z (put i y)-z (put i x):=by
    rw [dy H,pow_succ']
    exact mul_dvd_mul_left _ (P x (mem_range.mp Y) C y (mem_range.mp U) D)
  exact Pure.z_tint ((pow_dvd_pow _ (show d≤d+1 by omega)).trans K) K

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
