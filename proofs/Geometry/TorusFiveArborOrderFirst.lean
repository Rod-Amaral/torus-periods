import TorusFiveArborOrderSlice
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

theorem lateImpossible (odd:2<p) (H:Feasible p (a+1) n z)
    (late:n≤a+1+(d+1)):¬Prefix p (a+1) (d+1) z:=by
  intro P
  have pos:=Nat.pow_pos (prime p).pos (n:=a)
  have L:=top_limit H.free late (put_lt (0:F) pos) 0
  rw [load_step H.lip] at L
  have B:cross a d (0:F) z 0 0=(p-1)*p^a:=by
    unfold cross
    have I (l:F) (y:ℕ) (hy:y<p^a):matchAt p d 0 (0:F)
        ((put l y:ℤ)-put (0:F) 0) (z (put l y)-z (put (0:F) 0)):=by
      simp only [matchAt,ZMod.val_zero,Int.natCast_zero,mul_zero,zero_mul,Int.modEq_zero_iff_dvd,
        show 0+1+d=d+1 by omega]
      exact P _ (put_lt _ pos) _ (put_lt _ hy)
    calc
      _ = ∑l:F, if l≠0 then p^a else 0:=by
        apply sum_congr rfl
        intro l _
        by_cases U:l=0
        · simp [U]
        rw [ite_eq_left U]
        rw [←card_filter,filter_true_of_mem (fun y hy=>⟨U,I _ _ (mem_range.mp hy)⟩),card_range]
      _ = _:=by
        rw [←sum_filter,sum_const,smul_eq_mul]
        congr 1
        rw [←units_card p]
        apply congrArg Finset.card
        ext l
        simp
  rw [B] at L
  have:=Nat.mul_le_mul_right (p^a) (by omega:2≤p-1)
  omega

theorem earliest (odd:2<p) (H:Feasible p (a+1) n z):
    ∃t,n≥a+1+(t+1) ∧ Prefix p (a+1) t z ∧ ¬Prefix p (a+1) (t+1) z:=by
  classical
  have E:=H.high_odd odd
  let d:=n-(a+1)-1
  have D:∃t,¬Prefix p (a+1) (t+1) z:=⟨d,lateImpossible odd H (by unfold d;omega)⟩
  have K:Nat.find D≤d:=Nat.find_min' D (lateImpossible odd H (by unfold d;omega))
  refine ⟨Nat.find D,by unfold d at K;omega,?_,Nat.find_spec D⟩
  cases E₀:Nat.find D with
  | zero=>intro x hx y hy;rw [pow_zero];exact one_dvd _
  | succ t=>exact not_not.mp (Nat.find_min D (show t<Nat.find D by omega))

#print axioms earliest

end Orders

end Depth

end Torus.Pencil.Arbor
