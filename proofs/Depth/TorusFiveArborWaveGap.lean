import TorusFiveArborWaveLoom
namespace Torus.Pencil.Arbor.Depth.Wave
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan

theorem unused (L:Lip 3 z) (T:Tint 3 3 2 z f)
    (G:Gain 3 4 z f u) (X:x<27) (C₀:f x=u) (R:r≠0):load 3 3 r z x=0:=by
  apply sum_eq_zero
  intro y Y
  apply sum_eq_zero
  intro j U
  apply ite_eq_right
  rintro ⟨E,M⟩
  have B:(↑(3:ℕ):ℤ)^3∣z y-z x:=by
    have H:=Int.modEq_iff_dvd.mp M.symm
    have D:=((pow_dvd_pow _ (show 3≤j+1+3 by omega)).trans H)
    exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp D
  have Q:f y=u:=((T.diff X (mem_range.mp Y)).mpr B).symm.trans C₀
  have P₁:=Lens.through L G X (mem_range.mp Y) C₀ Q (mem_range.mp U) E.1
  have K:fits 3 (j+1) 3 0 ((y:ℤ)-x) (z y-z x):=by
    simp only [Torus.Tree.fits,Nat.cast_zero,mul_zero,zero_mul,Int.modEq_iff_dvd,zero_sub,dvd_neg]
    exact (pow_dvd_pow _ (by omega:j+1+3≤j+4)).trans P₁
  have :=match_res (Nat.lt_succ_self j) E M K
  exact R (by simpa using this.symm)

theorem free_gap (L:Lip 3 z) (T:Tint 3 3 2 z f)
    (G:Gain 3 4 z f u) (X:x<27) (C₀:f x=u) (R:r≠0):gap 3 3 r z x=0:=by
  apply Nat.eq_zero_of_le_zero
  apply gap_le
  intro y Y D
  rw [unused L T G Y (((T.diff X Y).mpr D).symm.trans C₀) R]
  exact Nat.zero_le _

theorem bad_gap (H:Feasible 3 4 n z) (T:Tint 3 4 3 z f) (Z:Prefix 3 4 3 z)
    (G:Gain 3 4 (child z i) (f ∘ put i) u) (X:x<27) (C₀:f (put i x)=u)
    (R:r≠0) (Y:0<matrix 3 f l v)
    (L:beam (matrix 3 f) i u r<beam (matrix 3 f) l v r):
    0<gap 4 3 r z (put i x):=by
  obtain ⟨y,W,D⟩:=present_iff.mpr (show 0<groupSize 3 3 (f ∘ put l) v from Y)
  have K:=le_gap (put_lt l W) (Z _ (put_lt i X) _ (put_lt l W)) r
  rw [load_step H.lip,load_step H.lip,crossing_at T W D,crossing_at T X C₀,
    unused (Lip.sub H.lip i) (T.down H.lip i) G X C₀ R] at K
  norm_num only at K
  omega

end Torus.Pencil.Arbor.Depth.Wave
