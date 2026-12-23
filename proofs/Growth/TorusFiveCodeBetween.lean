import TorusFiveCodePressure
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


structure Sisters (z:ℕ→ℤ) (i l:T) : Prop where
  valid:Feasible 3 2 6 z
  active:Active (root 3 z)
  ne:l≠i
  eq:root 3 z l=root 3 z i
  left:pressed z i
  right:pressed z l

variable (h:Sisters z i l)
include h

theorem Sisters.symm : Sisters z l i :=⟨h.valid,h.active,h.ne.symm,h.eq.symm,h.right,h.left⟩

theorem Sisters.quiet : Quiet 3 1 (child z i) :=
  no_second h.valid.lip h.valid.free h.active i

theorem Sisters.low (j t:T) : (3:ℤ)∣z (put l t.val)-z (put i j.val) := by
  rw [←Int.modEq_iff_dvd,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff,
    residue h.valid.lip,residue h.valid.lip]
  exact h.eq.symm

theorem Sisters.between (hd:0<d) (j r:T) :
    cross 1 d r z i j.val = ∑t:T,if matchAt 3 d 0 r ((put l t.val:ℤ)-put i j.val)
        (z (put l t.val)-z (put i j.val)) then 1 else 0 := by
  rw [cross,sum_eq_single_of_mem l (mem_univ _)]
  · rw [sum_digits 3 0]
    simp only [pow_zero,sum_range_one,put_zero,h.ne,ne_eq,not_false_eq_true,true_and]
  intro s _ sl
  apply sum_eq_zero
  intro y _
  apply ite_eq_right
  rintro ⟨si,w⟩
  have g:root 3 z s=root 3 z i:=by
    rw [←residue h.valid.lip s y,←residue h.valid.lip i j.val,ZMod.intCast_eq_intCast_iff]
    have v:=Int.modEq_iff_dvd.mp w
    have e:=(dvd_pow_self (3:ℤ) hd.ne').trans ((pow_dvd_pow _ (by omega:d≤0+1+d)).trans v)
    exact Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp ((dvd_sub_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _) _)).mp e))
  have C (k:T):root 3 z k=root 3 z i:=by
    have m:=mem_univ k
    rw [three s l i sl si h.ne] at m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact g
    · exact h.eq
    rfl
  obtain ⟨a,b,c⟩:=h.active
  exact c ((C a).trans (C b).symm)

omit h in
theorem hit_digit (v:(3:ℤ)^d∣z (put l t.val)-z (put i j.val)) (r:T) :
    matchAt 3 d 0 r ((put l t.val:ℤ)-put i j.val) (z (put l t.val)-z (put i j.val)) ↔
      readAt z d (z (put i j.val)) l t=r*(l-i) := by
  rw [matchAt,Nat.cast_ofNat,show 0+1+d=d+1 by omega,pow_succ,mul_assoc]
  have E:=Int.mul_ediv_cancel' v
  conv_lhs => lhs;rw [←E]
  have m {A B:ℤ}:(3:ℤ)^d*A≡(3:ℤ)^d*B [ZMOD (3:ℤ)^d*3] ↔ A≡B [ZMOD 3] :=
    ⟨fun h=>Int.ModEq.mul_left_cancel' (by positivity:(3:ℤ)^d≠0) h,fun h=>h.mul_left'⟩
  rw [m,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val,readAt,Nat.cast_ofNat]

#print axioms Sisters.between

end Torus.Pencil.Trio
