import TorusFiveArborBranchRayFrostSeven
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frost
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

theorem line_large (H:Lip 3 z)
    (P:∀y<3^(m+2),f y=B→matchAt 3 d 0 r ((y:ℤ)-put i x) (z y-z (put i x)))
    (Q:∀e:F,2*3^m+matrix f (m+1) e B≤groupSize 3 (m+2) f B):
    2*3^m≤load (m+2) d r z (put i x):=by
  rw [load_step H]
  apply le_trans _ (Nat.le_add_right _ _)
  have E:=Q i
  rw [sizes,←add_sum_erase _ _ (mem_univ i)] at E
  unfold matrix at E
  apply le_trans (show 2*3^m≤∑l∈univ.erase i,groupSize 3 (m+1) (f ∘ put l) B by omega)
  apply le_trans _ (sum_le_sum_of_subset (erase_subset i (univ:Finset (ZMod 3))))
  apply sum_le_sum
  intro l W
  rw [←card_filter]
  apply card_le_card
  intro y Y
  obtain ⟨Y,C⟩:=mem_filter.mp Y
  exact mem_filter.mpr ⟨Y,(mem_erase.mp W).1,P _ (put_lt l (mem_range.mp Y)) C⟩

theorem crowded (H:Lip 3 z) (R:(q:F)=r)
    (Q:∀j:F,2*3^m+matrix (f ∘ put l) (m+1) j B≤matrix f (m+2) l B)
    (Y:y<3^(m+2)) (B₁:f (put l y)=B)
    (P:∀w<3^(m+2),f (put l w)=B→fits 3 2 d q ((x:ℤ)-put l w) (z x-z (put l w))):
    2*3^m≤load (m+2) d r (child z l) y:=by
  obtain ⟨i,u,U,rfl⟩:=breakdown Y
  apply line_large (Lip.sub H l) _ Q
  intro v V C
  have E:fits 3 2 d q ((put l v:ℤ)-put l (put i u))
      (z (put l v)-z (put l (put i u))):=by
    simpa only [fits,←mul_sub,sub_sub_sub_cancel_left] using
      Int.ModEq.sub (P _ Y B₁) (P _ V C)
  rw [fits,dx,dy H,show 2+d=1+d+1 by omega,pow_succ' _ (1+d),
      mul_left_comm ((↑(3:ℕ):ℤ)^d*q) (↑(3:ℕ):ℤ) ((v:ℤ)-put i u)] at E
  apply one_digit R
  exact Int.ModEq.mul_left_cancel' (by decide:(↑(3:ℕ):ℤ)≠0) E

theorem diverse (H:Feasible 3 (m+3) n z) (T:Tint 3 (m+3) d z f)
    (L:l≠i) (V:A-B=r*(i-l)) (R:r≠0) (U:(q:F)=r)
    (G:3^(m+1)<groupSize 3 (m+2) (f ∘ put i) A)
    (Q:∀j:F,2*3^m+matrix (f ∘ put l) (m+1) j B≤matrix f (m+2) l B)
    (Y:y<3^(m+2)) (B₁:f (put l y)=B) (x:ℕ):
    ∃w<3^(m+2),f (put l w)=B ∧ ¬fits 3 2 d q ((x:ℤ)-put l w) (z x-z (put l w)):=by
  by_contra! P
  have E:=crowded H.lip U Q Y B₁ P
  have K:=T.count (i:=l) Y B₁ L.symm V
  have W:mass 3 (m+2) d z l y r i≤cross (m+2) d r z l y:=
    single_le_sum (f:=mass 3 (m+2) d z l y r) (fun _ _=>Nat.zero_le _) (mem_univ i)
  have J:=load_any (d:=d) H.free (put_lt l Y) R
  rw [load_step H.lip,pow_succ' 3 (m+1),pow_succ' 3 m] at J
  rw [pow_succ' 3 m] at G
  omega
theorem different (M:Rich (m+3) (t+1) D z f A)
    (H:Feasible 3 (m+3) n z) (T:Tint 3 (m+3) (t+1) z f)
    (N:A≠B) (G:3^(m+1)<groupSize 3 (m+2) (f ∘ put i) A)
    (Q:∀l:F,l≠i→∀j:F,2*3^m+matrix (f ∘ put l) (m+1) j B≤matrix f (m+2) l B):
    Rich (m+2) t D (child z i) (f ∘ put i) A:=by
  intro d K W r R x X C
  by_cases L:d=t+1
  · subst d
    let l:=i-(A-B)/r
    have P:l≠i:=by simp [l,div_ne_zero (sub_ne_zero.mpr N) R]
    have V:A-B=r*(i-l):=by
      rw [show i-l=(A-B)/r from sub_sub_cancel _ _,mul_div_cancel₀ _ R]
    have N₀:0<groupSize 3 (m+2) (f ∘ put l) B:=by
      have :=Q l P 0
      have :=Nat.pow_pos (by decide:0<3) (n:=m)
      unfold matrix at *
      omega
    obtain ⟨y,Y⟩:=card_pos.mp N₀
    obtain ⟨Y,B₁⟩:=mem_filter.mp Y
    have Y₁:=mem_range.mp Y
    obtain ⟨E,F₁⟩:=aim T X Y₁ (I:=i) (L:=l) C B₁ V P
    obtain ⟨q,_,U,F₂⟩:=extend E F₁ (by omega:0<m+3)
    obtain ⟨w,W₁,B₂,V₁⟩:=diverse H T P V R U G (Q l P) Y₁ B₁ (put i x)
    obtain ⟨E',F'⟩:=aim T X W₁ (I:=i) (L:=l) C B₂ V P
    obtain ⟨q',_,U',F₃⟩:=extend E' F' (by omega:0<m+3)
    exact ⟨q,q',U,U',separate F₃ V₁,anchor_limit H (put_lt l Y₁) E (by rw [U];exact R) F₂,
      anchor_limit H (put_lt l W₁) E' (by rw [U'];exact R) F₃⟩
  obtain ⟨q,q',U,U',E,J,J'⟩:=M _ (by omega) W r R _ (put_lt i X) C
  exact ⟨q,q',U,U',E,Bound.down H.lip J,Bound.down H.lip J'⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Frost
