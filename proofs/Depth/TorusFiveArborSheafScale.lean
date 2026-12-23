import TorusFiveArborSheafSweep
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

theorem difference (p d q t j:ℕ) [Fact p.Prime] (X Z:ℤ):
    band p j (d+t) X (residual p d q X Z) +
      p^(j+1)*(if (p:ℤ)^(j+1)∣X ∧ fits p (j+1+t) d q X Z then 1 else 0) =
    band p (j+1) (d+t) X (residual p d q X Z) +
      p^j*(if (p:ℤ)^(j+1)∣X ∧ fits p (j+t) d q X Z then 1 else 0):=by
  by_cases B:(p:ℤ)^(j+1)∣X
  · have E (a:ℕ):(p:ℤ)^(a+(d+t))∣residual p d q X Z ↔ fits p (a+t) d q X Z:=by
      rw [fits,residual,Int.modEq_iff_dvd,←neg_sub Z,dvd_neg,show a+(d+t)=a+t+d by omega]
    have I:(p:ℤ)^j∣X:=dvd_trans (pow_dvd_pow _ (Nat.le_succ j)) B
    rw [band_near I,band_near B,add_comm]
    simp [B,E]
  rw [band_far B]
  simp [B]

def sectionAt (p j d q t:ℕ) (z:ℕ→ℤ) (x:ℕ) (V:Finset ℕ):Finset ℕ:=
   V.filter (fun y:ℕ=>(p:ℤ)^j∣(y:ℤ)-x ∧ fits p (j+t) d q ((y:ℤ)-x) (z y-z x))

theorem scale (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U) (D:(q:F)=r) (A:x∈V)
    (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (S:0<t) (J:j+1+t≤k+1):
    (sectionAt p (j+1) d q (t-1) z x V).card=p*(sectionAt p (j+1) d q t z x V).card:=by
  have E:=sum_congr (s₁:=V) rfl (fun y _=>difference p d q t j ((y:ℤ)-x) (z y-z x))
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←card_filter,←card_filter,
    sweep H P R K L C D A G S (show j+t≤k+1 by omega),sweep H P R K L C D A G S J] at E
  have F₁:=Nat.add_left_cancel E
  apply Nat.eq_of_mul_eq_mul_left (show 0<p^j from Nat.pow_pos (prime p).pos)
  rw [←mul_assoc,←pow_succ,sectionAt,sectionAt,show j+1+(t-1)=j+t by omega]
  exact F₁.symm

end Torus.Pencil.Arbor.Depth.Sheaf
