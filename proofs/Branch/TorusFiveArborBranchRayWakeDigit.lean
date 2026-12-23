import TorusFiveArborBranchRayWakeCarry
namespace Torus.Pencil.Arbor.Depth.BranchRay.Wake
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c q' w' : ℕ} {X Z:ℤ}

open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Tide

def lift (q j:ℕ) (u:F):ℕ:=q+p^j*u.val

omit [Fact p.Prime] in
theorem lift_dvd (q j:ℕ) (u:F):(p:ℤ)^j∣(lift q j u:ℤ)-q:=by
  simp [lift]

theorem lift_base (D:(q:F)=r) (J:0<j) (u:F):(lift q j u:F)=r:=by
  have K:(p:ℤ)∣(lift q j u:ℤ)-q:=
    dvd_trans (dvd_pow_self _ J.ne') (lift_dvd q j u)
  rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast] at K
  exact K.symm.trans D

theorem distinct (q j:ℕ) (L:u≠o):
    Exact p j ((lift q j u:ℤ)-lift q j o):=by
  rw [show (lift q j u:ℤ)-lift q j o=(p:ℤ)^j*(u.val-o.val) by unfold lift;push_cast;ring]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
    ←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  simpa using L.symm

theorem choose_digit (E:Exact p 0 ((w:ℤ)-x))
    (W:matchAt p d 0 r ((w:ℤ)-x) (z w-z x)) (M:Meets p d q z x w j):
    ∃u:F,Meets p d (lift q j u) z x w (j+1):=by
  obtain ⟨s,_,_,V⟩:=Sector.extend E W (by omega:0<j+1)
  obtain ⟨k,K⟩:=Sector.precise E M (trim V (by omega:j≤j+1))
  let u:F:=k
  have N:(p:ℤ)∣(u.val:ℤ)-k:=by
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simp [u]
  have C:(p:ℤ)^(j+1)∣(lift q j u:ℤ)-s:=by
    rw [show (lift q j u:ℤ)-s=(p:ℤ)^j*(u.val-k) by
      unfold lift;push_cast;linear_combination -K,pow_succ]
    exact mul_dvd_mul_left _ N
  exact ⟨u,Sheaf.alter V E.1 C (by omega)⟩

omit [Fact p.Prime] in
theorem keep_lift (G:∀s∈V,(p:ℤ)^1∣(s:ℤ)-x) (q d j:ℕ) (u:F) (z:ℕ→ℤ):
    subsetCount p d q j x z V=subsetCount p d (lift q j u) j x z V:=by
  have W:panel p d q j x z V=panel p d (lift q j u) j x z V:=by
    exact filter_congr (fun y Y=>⟨fun M=>Sheaf.alter M (G y Y) (lift_dvd q j u) (by omega),
      fun M=>Sheaf.alter M (G y Y) (by rw [←neg_sub (lift q j u:ℤ),dvd_neg];exact lift_dvd q j u)
        (show j+1=1+j by omega)⟩)
  rw [subsetCount,subsetCount,W]

end Torus.Pencil.Arbor.Depth.BranchRay.Wake
