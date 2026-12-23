import TorusFiveArborSheafScale
namespace Torus.Pencil.Arbor.Depth.Sheaf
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
variable {e c : ℕ} {X Z:ℤ}

omit [Fact p.Prime] in
theorem origin (p j d q:ℕ) (z:ℕ→ℤ) (x:ℕ) (V:Finset ℕ):
    sectionAt p j d q 0 z x V=joint p j d z x V:=by
  apply filter_congr
  intro y _
  refine and_congr_right (fun B=>?_)
  have I:(p:ℤ)^(j+d)∣(p:ℤ)^d*q*((y:ℤ)-x):=by
    rw [add_comm,pow_add,mul_assoc]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right B _)
  exact ⟨fun T=>Int.ModEq.dvd_iff T |>.mpr I,fun J=>Int.modEq_iff_dvd.mpr (dvd_sub I J)⟩

theorem power (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U) (D:(q:F)=r) (A:x∈V)
    (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (S:0<j) (J:j+t≤k+1):
    (joint p j d z x V).card=p^t*(sectionAt p j d q t z x V).card:=by
  induction t with
  | zero=>rw [pow_zero,one_mul,origin]
  | succ t ih=>
    cases j with
    | zero=>omega
    | succ j=>
      have E:=scale H P R K L C D A G (by omega:0<t+1) J
      rw [Nat.add_sub_cancel] at E
      rw [ih (by omega),E,pow_succ,mul_assoc]

theorem divisibility (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U) (A:x∈V)
    (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (S:0<j) (J:j≤k+1):
    p^(k+1-j)∣(joint p j d z x V).card:=
  ⟨_,power H P R K L C (ZMod.natCast_zmod_val r) A G S (show j+(k+1-j)≤k+1 by omega)⟩

end Torus.Pencil.Arbor.Depth.Sheaf
