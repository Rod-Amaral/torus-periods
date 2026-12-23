import TorusFiveArborBranchRayForgeSide
namespace Torus.Pencil.Arbor.Depth.BranchRay.Foray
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
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.BranchRay.Ferry
open Torus.Pencil.Arbor.Depth.BranchRay.Forest
open Torus.Pencil.Arbor.Depth.BranchRay.Forge

/-- The extra output digit inside a fully occupied input row. -/
theorem next_tint (H:Lip 3 z) (T:Tint 3 (m+1) d z f) (S:Solid 3 m (f ∘ put i) A):
    Tint 3 m d (child z i) (tint 3 (d+1) z ∘ put i):=by
  intro u U v Y
  have E:=(T.diff (put_lt i U) (put_lt i Y)).mp ((S _ U).trans (S _ Y).symm)
  obtain ⟨w,Q,R⟩:=tint_diff (p:=3) E
  have W:w ≡ (tint 3 (d+1) z (put i v)).val - ((tint 3 (d+1) z (put i u)).val:ℤ) [ZMOD (3:ℤ)]:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_eq_intCast_iff]
    simpa using R
  rw [dy H,pow_succ'] at Q
  have K:child z i v-child z i u=(↑(3:ℕ):ℤ)^d*w:=
    mul_left_cancel₀ (by decide:(↑(3:ℕ):ℤ)≠0) (by rw [Q,mul_assoc])
  rw [K,pow_succ]
  exact W.mul_left'

theorem line_le (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A) (R:r≠0)
    (P:0<Matrix.rays (matrix f (a+1)) i A r)
    (E:Tint 3 (a+1) d (child z i) g) (B:F):
    groupSize 3 (a+1) (fun u:ℕ=>g u-r*u) B≤3^a:=by
  obtain ⟨l,I,x,X,D⟩:∃l:F,i≠l ∧ ∃x<3^(a+1),f (put l x)-A=r*(l-i):=by
    rw [Matrix.rays] at P
    rcases (show ∀a b:ℕ,0<a+b→0<a ∨ 0<b by intros;omega) _ _ P with L|L
    · obtain ⟨x,X,D⟩:=Wave.present_iff.mpr L
      exact ⟨i+1,by simp,x,X,by rw [show f (put _ x)=_ from D];ring⟩
    obtain ⟨x,X,D⟩:=Wave.present_iff.mpr L
    exact ⟨i-1,Ne.symm (by simp),x,X,by rw [show f (put _ x)=_ from D];ring⟩
  let V:=(range (3^(a+1))).filter (fun u:ℕ=>g u-r*u=B)
  change #V≤_
  by_cases Z:V.Nonempty
  · obtain ⟨u,F₁⟩:=Z
    have Y:=mem_range.mp (mem_filter.mp F₁).1
    obtain ⟨K,L⟩:=aim T (I:=i) (L:=l) Y X (S _ Y) rfl (ρ:=r)
      (by linear_combination -D) I.symm
    rw [←card_image_of_injective V (put_injective i)]
    apply projection H.free (put_lt l X) K R L (by omega:1<a+2) (by decide)
    · intro v W
      obtain ⟨y,M,rfl⟩:=mem_image.mp W
      exact mem_range.mpr (put_lt i (mem_range.mp (mem_filter.mp M).1))
    intro v W
    obtain ⟨y,M,rfl⟩:=mem_image.mp W
    have J:g y-g u=r*((y:F)-u):=by
      have N:g y-r*y=B:=(mem_filter.mp M).2
      have O:g u-r*u=B:=(mem_filter.mp F₁).2
      linear_combination N-O
    exact Sector.transfer H.lip i ⟨by simp,line_match E Y (mem_range.mp (mem_filter.mp M).1) J⟩
  rw [not_nonempty_iff_eq_empty.mp Z,card_empty];exact Nat.zero_le _

theorem line_eq (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (S:Solid 3 (a+1) (f ∘ put i) A) (R:r≠0)
    (P:0<Matrix.rays (matrix f (a+1)) i A r)
    (E:Tint 3 (a+1) d (child z i) g) (l B:F):
    matrix g a l B+Matrix.rays (matrix g a) l B r=3^a:=by
  let v:=fun u:ℕ=>g u-r*u
  let t:=B-r*l
  have K:groupSize 3 (a+1) v t=3^a:=by
    have :=line_le H T S R P E t
    have :=line_le H T S R P E (t+1)
    have :=line_le H T S R P E (t-1)
    have X:=Peak.three_labels v (a+1) t one_ne_zero
    rw [pow_succ'] at X
    unfold v at *
    omega
  have L (w:F):groupSize 3 a (v ∘ put w) t=matrix g a w (t+r*w):=by
    unfold matrix groupSize
    simp only [v,Function.comp_apply,put_cast,sub_eq_iff_eq_add]
  rw [row_sum (i:=l) a v t zero_ne_one,L,L,L,show t+r*l=B by unfold t;ring,
    show t+r*(l+1)=B+r by unfold t;ring,show t+r*(l-1)=B-r by unfold t;ring] at K
  exact K

end Torus.Pencil.Arbor.Depth.BranchRay.Foray
