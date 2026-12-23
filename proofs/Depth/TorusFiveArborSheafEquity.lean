import TorusFiveArborSheafJump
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

def joint (p k d:ℕ) (z:ℕ→ℤ) (x:ℕ) (V:Finset ℕ):Finset ℕ:=
  V.filter (fun y:ℕ=>(p:ℤ)^k∣(y:ℤ)-x ∧ (p:ℤ)^(k+d)∣z y-z x)

def strand (k d:ℕ) (r:F) (z:ℕ→ℤ) (x:ℕ) (V:Finset ℕ):Finset ℕ:=
  V.filter (fun y:ℕ=>(p:ℤ)^k∣(y:ℤ)-x ∧ matchAt p d k r ((y:ℤ)-x) (z y-z x))

theorem equity (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U) (A:x∈V)
    (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x):
    (joint p k d z x V).card=p*(strand k d r z x V).card:=by
  have E:=sum_congr (s₁:=V) rfl (fun y _=>jump K d r z x y)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←card_filter,←card_filter,
    measure H P R K L C A G le_rfl (Nat.le_succ k),
    measure H P R K L C A G (Nat.le_succ k) le_rfl] at E
  have T:p^k=p^(k-1)*p:=by rw [←pow_succ,Nat.sub_add_cancel K]
  have F₁:=Nat.add_left_cancel E
  exact Nat.eq_of_mul_eq_mul_left (show 0<p^(k-1) from Nat.pow_pos (prime p).pos)
    (by rw [←mul_assoc,←T];exact F₁.symm)

theorem multiple (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U) (A:x∈V)
    (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x):
    p∣(joint p k d z x V).card:=
  ⟨_,equity H P R K L C A G⟩

end Torus.Pencil.Arbor.Depth.Sheaf
