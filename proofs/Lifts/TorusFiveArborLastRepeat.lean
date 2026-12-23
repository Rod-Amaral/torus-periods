import TorusFiveArborLastSlot
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

theorem slot_full (H:Feasible p (m+1) n z) (N:β≠α)
    (Q:slope (paint p m z x) α β=r):
    Full p m 0 z r (slot p m x α) (slot p m x β):=by
  have E:=(slot_exact (m:=m) (x:=x) N)
  refine ⟨E,?_⟩
  apply tint_match (U:=(β.val:ℤ)-α.val) (by rw [add_zero]; exact H.lip E.1)
  · simp only [slot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow];ring
  simpa [paint] using (div_eq_iff (sub_ne_zero.mpr N)).mp Q

omit [Fact p.Prime] in
theorem slot_inj (P:0<p) (x m:ℕ):Function.Injective (slot p m x):=by
  intro α β E
  have Q:=Nat.eq_of_mul_eq_mul_left (Nat.pow_pos P) (Nat.add_left_cancel E)
  let : NeZero p:=⟨P.ne'⟩
  exact ZMod.val_injective p Q

theorem slot_unique (H:Feasible p (m+1) n z) (X:x<p^m) (R:r≠0)
    (N:β≠α) (M:γ≠α)
    (Q:slope (paint p m z x) α β=r) (P:slope (paint p m z x) α γ=r):β=γ:=by
  by_contra D
  have V:=slot_full H M P
  exact (slot_full H N Q).alone H (slot_lt X _) (slot_lt X _) (slot_lt X _)
    ((slot_inj (prime p).pos x m).ne (Ne.symm D)) (.inl R) ⟨m,Nat.lt_succ_self m,V⟩

theorem repeats (H:Feasible p (m+1) n z) (O:2<p) (X:x<p^m) :
    ∃α β:ZMod p,β≠α ∧ paint p m z x β=paint p m z x α:=by
  let f:=paint p m z x
  by_contra! L
  have I:Function.Injective f:=fun u v E=>Classical.byContradiction fun N=>L v u N E
  have one (u) : (part f u).card ≤ 1 :=
    card_le_one.mpr fun _ X _ Y=> I ((mem_part.mp X).trans (mem_part.mp Y).symm)
  have cap (r u:ZMod p) : (part (Torus.Tree.shear f r) u).card ≤ 2 := by
    by_cases R:r=0
    · rw [R,show Torus.Tree.shear f 0 = f by ext x; simp [Torus.Tree.shear]]
      exact (one u).trans (by decide)
    have E: ((part (Torus.Tree.shear f r) u).erase u).card≤1 := by
      apply card_le_one.mpr
      intro i A j B
      obtain ⟨N,K⟩:=mem_erase.mp A
      obtain ⟨M,W⟩:=mem_erase.mp B
      exact slot_unique H X R N M
        ((shear_slope N).mp (mem_part.mp K)) ((shear_slope M).mp (mem_part.mp W))
    rw [card_erase_of_mem (mem_part.mpr rfl)] at E
    omega
  have J:=arc_repeats O f cap
  obtain ⟨u,U⟩:=card_pos.mp (show 0<(repeated f).card by omega)
  exact (one u).not_gt (by rw [(mem_filter.mp U).2];decide)

end Last

end Torus.Chain.Canopy
