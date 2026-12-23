import TorusFiveArborBranchRayBound
namespace Torus.Pencil.Arbor.Depth.BranchRay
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

theorem full_line (H:Lip 3 z)
    (P:∀y<3^(m+2),f y=B→matchAt 3 d 0 r ((y:ℤ)-put i x) (z y-z (put i x)))
    (Q:∀l:F,3^m≤groupSize 3 (m+1) (f ∘ put l) B):
    2*3^m≤load (m+2) d r z (put i x):=by
  rw [load_step H]
  apply le_trans _ (Nat.le_add_right _ _)
  have E:2*3^m=∑_∈univ.erase i,3^m:=by simp [card_erase_of_mem,ZMod.card]
  rw [E]
  apply le_trans _ (sum_le_sum_of_subset (erase_subset i (univ:Finset (ZMod 3))))
  apply sum_le_sum
  intro l W
  apply (Q l).trans
  rw [←card_filter]
  apply card_le_card
  intro y Y
  obtain ⟨Y,C⟩:=mem_filter.mp Y
  exact mem_filter.mpr ⟨Y,(mem_erase.mp W).1,P _ (put_lt l (mem_range.mp Y)) C⟩

theorem packed (H:Lip 3 z) (R:(q:F)=r)
    (Q:∀j:F,3^m≤groupSize 3 (m+1) ((f ∘ put l) ∘ put j) B)
    (Y:y<3^(m+2)) (B₁:f (put l y)=B)
    (P:∀w<3^(m+2),f (put l w)=B→fits 3 2 d q ((x:ℤ)-put l w) (z x-z (put l w))):
    2*3^m≤load (m+2) d r (child z l) y:=by
  obtain ⟨i,u,U,rfl⟩:=breakdown Y
  apply full_line (Lip.sub H l) _ Q
  intro v V C
  have E:fits 3 2 d q ((put l v:ℤ)-put l (put i u))
      (z (put l v)-z (put l (put i u))):=by
    simpa only [fits,←mul_sub,sub_sub_sub_cancel_left] using
      Int.ModEq.sub (P _ Y B₁) (P _ V C)
  rw [fits,dx,dy H,show 2+d=1+d+1 by omega,pow_succ' _ (1+d),
      mul_left_comm ((↑(3:ℕ):ℤ)^d*q) (↑(3:ℕ):ℤ) ((v:ℤ)-put i u)] at E
  apply one_digit R
  exact Int.ModEq.mul_left_cancel' (by decide:(↑(3:ℕ):ℤ)≠0) E

theorem spaced (H:Feasible 3 (m+3) n z) (T:Tint 3 (m+3) d z f)
    (L:l≠i) (V:A-B=r*(i-l)) (R:r≠0) (U:(q:F)=r)
    (G:3^(m+1)<groupSize 3 (m+2) (f ∘ put i) A)
    (Q:∀j:F,3^m≤groupSize 3 (m+1) ((f ∘ put l) ∘ put j) B)
    (Y:y<3^(m+2)) (B₁:f (put l y)=B) (x:ℕ):
    ∃w<3^(m+2),f (put l w)=B ∧ ¬fits 3 2 d q ((x:ℤ)-put l w) (z x-z (put l w)):=by
  by_contra! P
  have E:=packed H.lip U Q Y B₁ P
  have K:=T.count (i:=l) Y B₁ L.symm V
  have W:mass 3 (m+2) d z l y r i≤cross (m+2) d r z l y:=
    single_le_sum (f:=mass 3 (m+2) d z l y r) (fun _ _=>Nat.zero_le _) (mem_univ i)
  have J:=load_any (d:=d) H.free (put_lt l Y) R
  rw [load_step H.lip,pow_succ' 3 (m+1),pow_succ' 3 m] at J
  rw [pow_succ' 3 m] at G
  omega
end Torus.Pencil.Arbor.Depth.BranchRay
