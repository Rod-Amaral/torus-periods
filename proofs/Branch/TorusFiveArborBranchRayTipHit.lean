import TorusFiveArborReserveTipLaw
import TorusFiveArborBranchRayScaledFrozen
namespace Torus.Pencil.Arbor.Depth.BranchRay.Tips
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
open Torus.Pencil.Arbor.Depth.Tip
variable {J L H₀:ZMod 3}

def Hit (d:ℕ) (r:F) (z:ℕ→ℤ) (i:F) (x:ℕ) (l:F) (y:ℕ) : Prop :=
  matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x))

theorem Hit.symm (V:Hit d r z i x l y):Hit d r z l y i x:=by
  simpa only [Hit,matchAt,neg_sub,←mul_neg] using (Int.ModEq.neg V)

theorem Hit.color (T:Tint 3 (m+1) t z f)
    (X:x<3^m) (Y:y<3^m) (C:f (put i x)=A) (K:t<d)
    (V:Hit d r z i x l y):f (put l y)=A:=by
  rw [←C]
  apply Eq.symm
  apply (T.diff (put_lt i X) (put_lt l Y)).mpr
  apply dvd_trans (pow_dvd_pow _ (show t+1≤d from K))
  exact ((Int.ModEq.of_dvd (pow_dvd_pow _ (by omega:d≤0+1+d)) V).dvd_iff).mpr
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

theorem Hit.only (L:l≠i) (V:Hit d r z i x l y) (W:Hit d h z i x l y):r=h:=by
  have E:Exact 3 0 ((put l y:ℤ)-put i x):=by
    refine ⟨by simp,?_⟩
    rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      put_cast,put_cast]
    exact Ne.symm L
  have Q:fits 3 1 d h.val ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=W
  simpa only [ZMod.natCast_zmod_val] using (match_res (by decide:0<1) E V Q).symm

theorem single_mass (m d:ℕ) (z:ℕ→ℤ) (i:F) (x:ℕ) (r l:F):
    mass 3 m d z i x r l≤cross m d r z i x:=
  single_le_sum (f:=mass 3 m d z i x r) (fun _ _=>Nat.zero_le _) (mem_univ l)

theorem Hit.positive (L:l≠i) (Y:y<3^m) (V:Hit d r z i x l y):0<cross m d r z i x:=by
  apply lt_of_lt_of_le _ (single_mass _ _ _ _ _ _ l)
  unfold mass
  rw [←card_filter]
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,L,V⟩⟩

theorem mass_witness (V:0<mass 3 m d z i x r l):
    l≠i ∧ ∃y<3^m,Hit d r z i x l y:=by
  unfold mass at V
  rw [←card_filter] at V
  obtain ⟨y,Y⟩:=card_pos.mp V
  obtain ⟨Y,L,W⟩:=mem_filter.mp Y
  exact ⟨L,y,mem_range.mp Y,W⟩
end Torus.Pencil.Arbor.Depth.BranchRay.Tips
