import TorusFiveArborSpillRaise
namespace Torus.Pencil.Arbor.Depth.Spill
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
open Torus.Pencil.Arbor.Depth.Wave
variable {c e₀ j₀ t₀ r₀:ZMod 3} {α β:F→F}
open Torus.Pencil.Arbor.Depth.Stream

theorem carry (L:Lip 3 z) (V:Prefix 3 (a+1) d (node z i j₀))
    (X:x<3^(a+1)) (Y:y<3^(a+1)):
    z (put i (put j₀ x)) ≡ z (put i (put j₀ y)) [ZMOD (↑(3:ℕ):ℤ)^(d+1)]:=by
  rw [Int.modEq_iff_dvd,dy L]
  exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (V.mod_put (Lip.sub L i) X Y)) _

theorem align (H:Feasible 3 (a+3) n z) (P₁:¬Active (root 3 z)) (N:l≠i)
    (G:Quiet 3 (a+1) (node z i j₀))
    (W:¬Quiet 3 (a+1) (Torus.Tree.cut 3 (a+1) (node z i j₀)))
    (V:Prefix 3 (a+1) d (node z i j₀)) (U:Prefix 3 (a+2) d (child z l)):
    z (put i (put j₀ 0))≡z (put l 0) [ZMOD (↑(3:ℕ):ℤ)^(d+1)]:=by
  induction d with
  | zero=>
    rw [pow_one,←ZMod.intCast_eq_intCast_iff,residue H.lip,residue H.lip]
    exact Classical.byContradiction (fun g=>P₁ ⟨i,l,g⟩)
  | succ d ih=>
    have E:=ih (V.lower (Nat.le_succ d)) (U.lower (Nat.le_succ d))
    obtain ⟨k,K⟩:=Int.modEq_iff_dvd.mp E
    by_contra D
    have Z:(k:F)≠0:=by
      intro A
      have K₁:(↑(3:ℕ):ℤ)∣k:=(ZMod.intCast_zmod_eq_zero_iff_dvd k 3).mp A
      exact D (Int.modEq_iff_dvd.mpr (by rw [K,pow_succ];exact mul_dvd_mul_left _ K₁))
    let r:=(k:F)/(l-i)
    have R:r≠0:=div_ne_zero Z (sub_ne_zero.mpr N)
    obtain ⟨x,X,L⟩:=external H R G W (Nat.succ_pos d) V
    have C:=carry H.lip V X (by positivity:0<3^(a+1))
    have M (y:ℕ) (Y:y∈range (3^(a+2))):
        matchAt 3 (d+1) 0 r ((put l y:ℤ)-put i (put j₀ x)) (z (put l y)-z (put i (put j₀ x))):=by
      rw [matchAt,show 0+1+(d+1)=d+1+1 by omega]
      apply ((U.mod_put H.lip (mem_range.mp Y) (by positivity:0<3^(a+2))).sub C).trans
      rw [K,mul_assoc,pow_succ]
      apply Int.ModEq.mul_left'
      rw [← ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm
    apply L.not_ge
    rw [Torus.Tree.cross]
    apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ l))
    rw [sum_congr rfl (g:=fun _=>1) (fun y hy=>ite_eq_left ⟨N,M y hy⟩)]
    simp

end Torus.Pencil.Arbor.Depth.Spill
