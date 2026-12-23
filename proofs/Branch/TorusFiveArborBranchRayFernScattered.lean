import TorusFiveArborBranchRayFernExtra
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


def Scattered (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀i:F,∃n:ℕ,Deviant (child z i) (f ∘ put i) A n

theorem Scattered.large (G:Scattered z f A) (H:Feasible 3 4 n z) (T:Tint 3 4 3 z f) (i:F):
    ∃C:F,16≤stripe 3 f (tint 3 4 z) A i C:=by
  obtain ⟨_,V⟩:=G i
  apply Chunk.stripe _ H.lip (by decide)
  apply V.sixteen
  intro r R
  let l:=i+1
  let B:=A+r
  have I:i≠l:=by simp [l]
  have O:A≠B:=by simp [B,R]
  have E:A-B=r*(i-l):=by unfold B l;ring
  obtain ⟨_,P⟩:=G l
  obtain ⟨x,X⟩:=card_pos.mp (lt_of_lt_of_le (by decide:0<4) (P.minority O))
  obtain ⟨Y,C⟩:=mem_filter.mp X
  exact screen (f:=f) (i:=i) (a:=0) (m:=2) H T I R E (mem_range.mp Y) C
    (Reciprocal.Block.same 3 3 (child z i)) (agree_digit V.color A)

theorem Scattered.mass (G:Scattered z f A) (O:A≠B):12≤groupSize 3 4 f B:=by
  have D (i:F):4≤matrix f 3 i B:=by
    obtain ⟨_,V⟩:=G i
    exact V.minority O
  rw [matrix_sum f 3,sumcol]
  have :=D 0;have :=D 1;have :=D 2
  omega

theorem Scattered.close (G:Scattered z f A) (H:Feasible 3 4 n z) (T:Tint 3 4 3 z f)
    (D:∀r:F,r≠0 → ∀x<3^4,f x=A → load 4 4 r z x<16):False:=by
  obtain ⟨B,W⟩:=G.large H T 0
  obtain ⟨_,V⟩:=G 1
  have E (x:ℕ) (X:x<3^3) (C:f (put (1:F) x)=A):tint 3 4 z (put (1:F) x)=B:=by
    by_contra Y
    let r:=tint 3 4 z (put (1:F) x)-B
    have R:r≠0:=sub_ne_zero.mpr Y
    have K:=stripe_load T X C rfl r
    rw [rays_ext _ (by decide:(1:F)≠0) (by decide:(1:F)≠2) (by decide),
      show tint 3 4 z (put (1:F) x)+r*(0-1)=B by unfold r;ring] at K
    have :=D r R _ (put_lt (1:F) X) C
    norm_num only [Nat.reduceAdd] at K
    omega
  apply V.different
  intro x X C y Y L
  have K:=equal_tint (agree_digit T A _ (put_lt (1:F) X) C _ (put_lt (1:F) Y) L)
    ((E _ Y L).trans (E _ X C).symm)
  rw [dy H.lip,pow_succ'] at K
  exact (mul_dvd_mul_iff_left (by decide:(↑(3:ℕ):ℤ)≠0)).mp K

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
