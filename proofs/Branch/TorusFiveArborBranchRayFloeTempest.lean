import TorusFiveArborBranchRayFloeSplit
namespace Torus.Pencil.Arbor.Depth.BranchRay.Floe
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
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost

structure Tempest (a D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F) : Prop where
  fit:Fit a D z f A
  rays:∀d:ℕ,a<d → d<D → ∀r:F,r≠0 → Field a d z f A r
  rate:∀d:ℕ,a<d → d<D → ∀r:F,r≠0 → ∀x<3^(a+1),f x=A → 27*load (a+1) d r z x≤17*3^a

theorem Tempest.down (G:Tempest (a+1) D z f A) (H:Feasible 3 (a+2) n z)
    (T:Tint 3 (a+2) (a+1) z f)
    (N:A≠B) (J:∀l:F,10*3^(a+1)≤27*matrix f (a+1) l B) (i:F):
    Tempest a D (child z i) (f ∘ put i) A:=by
  have K (r:F) (R:r≠0):∃l:F,l≠i ∧ A-B=r*(i-l):=by
    let l:=i-(A-B)/r
    exact ⟨l,by simp [l,div_ne_zero (sub_ne_zero.mpr N) R],
      by rw [show i-l=(A-B)/r from sub_sub_cancel _ _,mul_div_cancel₀ _ R]⟩
  refine ⟨subfit H.lip G.fit i,?_,?_⟩
  · intro d U V r R
    by_cases M:d=a+1
    · subst d
      obtain ⟨l,I,E⟩:=K r R
      have L:0<matrix f (a+1) l B:=by
        have :=J l;have :=(show 0<3^(a+1) by positivity);omega
      unfold matrix at L
      obtain ⟨y,Y⟩:=card_pos.mp L
      obtain ⟨Y₁,C⟩:=mem_filter.mp Y
      apply field H T _ I R (mem_range.mp Y₁)
      · rw [show f (put l y)=B from C];exact E
      intro x X C₀ w W C₁ Q
      exact (pow_dvd_pow _ (show a+1+(a+1)≤a+1+D by omega)).trans
        (G.fit _ (put_lt i X) C₀ _ (put_lt i W) C₁
          (by rw [dx,pow_succ'];exact mul_dvd_mul_left _ Q))
    exact (G.rays d (by omega) V _ R).down H.lip i
  intro d U V r R x X C
  by_cases M:d=a+1
  · subst d
    obtain ⟨l,I,E⟩:=K r R
    have L:=anchor_count T (i:=i) X C I (r:=r) (A:=A) (U₀:=B) (by linear_combination -E)
    have D₁:=load_any (d:=a+1) H.free (put_lt i X) R
    rw [load_step H.lip] at D₁
    have Q:=J l
    unfold matrix at Q
    rw [pow_succ'] at D₁ Q
    omega
  have W:=G.rate d (by omega) V _ R _ (put_lt i X) C
  rw [load_step H.lip,pow_succ'] at W
  omega

theorem Tempest.root (P:Fit a (a+1) z f A):Tempest a (a+1) z f A:=by
  exact ⟨P,fun _ _ _=>by omega,fun _ _ _=>by omega⟩


theorem Tempest.all (G:Tempest 2 D z f A):Wind 2 D z f A:=by
  refine ⟨G.fit,G.rays,?_⟩
  intro d K W r R x X C
  have :=G.rate d K W _ R x X C
  norm_num only [Nat.reducePow,Nat.reduceMul] at this ⊢
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Floe
