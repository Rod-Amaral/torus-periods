import TorusFiveArborBraidRoute
namespace Torus.Pencil.Arbor.Depth.Braid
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
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem no_out (T:Tint 3 (a+1) t z f)
    (G:PartialPrefix 3 (a+1) (d+1) z f u) (J:t<d)
    (X:x<3^a) (C₀:f (put i x)=u) (R:r≠0):cross a d r z i x=0:=by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro y Y
  apply ite_eq_right
  rintro ⟨O,M⟩
  have K:(↑(3:ℕ):ℤ)^d∣z (put l y)-z (put i x):=by
    have H:=Int.modEq_iff_dvd.mp M.symm
    have D:=((pow_dvd_pow _ (show d≤0+1+d by omega)).trans H)
    exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp D
  have V:=put_lt i X
  have W:=put_lt l (mem_range.mp Y)
  have Q:f (put l y)=u:=((T.diff V W).mpr ((pow_dvd_pow _ J).trans K)).symm.trans C₀
  have U:=G _ V C₀ _ W Q
  have E:Exact 3 0 ((put l y:ℤ)-put i x):=by
    rw [Exact,pow_zero,pow_one]
    refine ⟨one_dvd _,?_⟩
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast,
      put_cast,put_cast]
    exact Ne.symm O
  have A:fits 3 (0+1) d 0 ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=by
    simp only [Torus.Tree.fits,Nat.cast_zero,mul_zero,zero_mul,Int.modEq_iff_dvd,zero_sub,dvd_neg]
    exact (pow_dvd_pow _ (by omega:0+1+d≤d+1)).trans U
  have:=match_res (Nat.lt_succ_self 0) E M A
  exact R (by simpa using this.symm)

def Break (a d:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop :=
  (∀r:F,r≠0 → load (a+1) d r z x=0) ∧
  ∃s r:F,s≠0 ∧ r≠0 ∧ 4*3^a≤3*gap (a+1) 0 s z x+3*gap (a+1) 1 r z x

theorem wrap (L:Lip 3 z) (T:Tint 3 (a+2) t z f)
    (G:PartialPrefix 3 (a+2) (d+1) z f u) (J:t<d)
    (X:x<3^(a+1)) (C₀:f (put i x)=u) (B:Break a d (child z i) x):
    Break (a+1) d z (put i x):=by
  obtain ⟨V,s,r,U,R,K⟩:=B
  refine ⟨fun o O=>?_,s,r,U,R,?_⟩
  · rw [load_step L,no_out T G J X C₀ O,V _ O,mul_zero,zero_add]
  have A:=gap_branch L i (a+1) 0 x s
  have E:=gap_branch L i (a+1) 1 x r
  rw [pow_succ']
  omega

end Torus.Pencil.Arbor.Depth.Braid
