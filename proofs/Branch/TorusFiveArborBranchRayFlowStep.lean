import TorusFiveArborBranchRayFlowWind
namespace Torus.Pencil.Arbor.Depth.BranchRay.Flow
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y q c j u v:ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r:ZMod p} {X Z:ℤ}

theorem cap (H:Feasible p (m+1) n z) (X:x<p^m) (R:r≠0) (i:ZMod p) (D:ℕ):
    cross m D r z i x+p*toll p m (child z i) x D r≤p^m:=by
  have K:=load_any (d:=D) H.free (put_lt i X) R
  rw [load_step H.lip] at K
  unfold toll gap
  obtain ⟨y,Y,V⟩:=exists_mem_eq_sup _ (nonempty_range_iff.mpr (pow_ne_zero m (prime p).ne_zero))
    (fun u=>if (p:ℤ)^D∣child z i u-child z i x then
      load m D r (child z i) u-load m D r (child z i) x else 0)
  rw [V]
  split
  next W=>
    have L:=load_any (d:=D) H.free (put_lt i (mem_range.mp Y)) R
    rw [load_step H.lip,←identical_cross H.lip W] at L
    rcases le_total (load m D r (child z i) y) (load m D r (child z i) x) with P|P
    · rwa [Nat.sub_eq_zero_of_le P,add_zero]
    rwa [Nat.add_sub_of_le P]
  rwa [add_zero]

theorem budget (H:Feasible p (m+1) n z) (X:x<p^m) (i:ZMod p) (D:ℕ):
    (∑r∈units p,cross m D r z i x)+p*(∑r∈units p,toll p m (child z i) x D r)≤
      (p-1)*p^m:=by
  rw [mul_sum,←sum_add_distrib]
  apply le_trans (sum_le_sum (fun r R=>cap H X (mem_units.mp R) i D))
  simp [units_card]

theorem step (H:Feasible p (m+1) n z) (P:Prefix p (m+1) D z)
    (X:x<p^m) (i:ZMod p) (b:ℕ):
    p*need p m (b+1) D (child z i) x ≤ need p (m+1) b (D+1) z (put i x):=by
  have K:=budget H X i D
  have W:=crossing P i X (b+1)
  have L:=late H.lip i m x b (D+1)
  rw [wind,split p (fun d r=>cross m d r z i x)] at W
  rw [need,split p (toll p m (child z i) x),mul_add]
  unfold wind need at L
  unfold need
  omega

theorem step_three (H:Feasible 3 (m+1) n z) (P:Prefix 3 (m+1) D z)
    (X:x<3^m) (i:ZMod 3) (b:ℕ):
    3*Reserve.need m (b+1) D (child z i) x ≤ Reserve.need (m+1) b (D+1) z (put i x):=by
  rw [←need_three,←need_three]
  exact step H P X i b
end Torus.Pencil.Arbor.Depth.BranchRay.Flow
