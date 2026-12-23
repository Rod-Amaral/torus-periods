import TorusFiveArborSheafCover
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

noncomputable def mass (h d:ℕ) (r:F) (z:ℕ→ℤ) (x y:ℕ):ℕ:=
   ∑q∈rays h r,if Meets p d q z x y h then 1 else 0

theorem measure (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U) (A:x∈V)
    (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (S:k≤h) (J:h≤k+1):
    ∑ y∈V,mass h d r z x y = p^b:=by
  unfold mass
  rw [sum_comm]
  have E (q:ℕ) (Q:q∈rays h r):
      (∑y∈V,if Meets p d q z x y h then 1 else 0:ℕ)=p^(b+1-h):=by
    rw [←card_filter,uniform H P R K L C (mem_filter.mp Q).2 A G S J]
  rw [sum_congr rfl E,sum_const,smul_eq_mul,number (by omega),←pow_add,
    show h-1+(b+1-h)=b by omega]

theorem far (E:Exact p j ((y:ℤ)-x)) (K:j<h) (d:ℕ) (r:F) (z:ℕ→ℤ):
    mass h d r z x y = if matchAt p d j r ((y:ℤ)-x) (z y-z x) then p^j else 0:=by
  unfold mass
  split
  next M=>
    rw [←hits_class K E M]
    rw [rays,sum_filter]
    refine sum_congr rfl ?_
    intro q _
    by_cases W:Meets p d q z x y h
    · rw [ite_eq_left (match_res K E M W),ite_eq_left W,ite_eq_left (show fits p h d q _ _ from W)]
    have N:¬fits p h d q ((y:ℤ)-x) (z y-z x):=W
    simp [W,N]
  next M=>
    apply sum_eq_zero
    intro q Q
    apply ite_eq_right
    intro W
    have I:Meets p d q z x y (j+1):=trim W K
    exact M ((signal I (mem_filter.mp Q).2).resolve_right (not_not.mpr E.1))

end Torus.Pencil.Arbor.Depth.Sheaf
