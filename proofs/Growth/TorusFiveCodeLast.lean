import TorusFiveCodeSwap
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {U:ℤ}
theorem see_zero (u:(3:ℤ)^d∣z (put i j.val)-U) (v:(3:ℤ)^d∣z (put l t.val)-U) :
    (3:ℤ)^(d+1)∣z (put l t.val)-z (put i j.val) ↔ readAt z d U l t=readAt z d U i j := by
  have g:=seen u v 0
  rw [matchAt,show 0+1+d=d+1 by omega] at g
  simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,zero_mul,add_zero] at g
  rw [Int.modEq_comm,Int.modEq_iff_dvd,sub_zero] at g
  exact g

theorem see_base (g:matchAt 3 d 0 r ((put l t.val:ℤ)-put i j.val)
    (z (put l t.val)-z (put i j.val))) : (3:ℤ)^d∣z (put l t.val)-z (put i j.val) := by
  have e:=(pow_dvd_pow (3:ℤ) (by omega:d≤0+1+d)).trans (Int.modEq_iff_dvd.mp g)
  exact (dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp e

variable (h:Sisters z i l)
include h

theorem Sisters.last (X:Stencil z i U) (Y:Stencil z l U) (j r:T)
    (v:readAt z 2 U i j=Y.singleD) :
    cross 1 3 r z i j.val=
    if matchAt 3 3 0 r ((put l Y.C.val:ℤ)-put i j.val) (z (put l Y.C.val)-z (put i j.val))
      then 1 else 0 := by
  rw [h.between (by decide),sum_eq_single_of_mem Y.C (mem_univ _)]
  intro t _ tc
  apply ite_eq_right
  intro w
  have u:=(see_zero (X.shared j) (Y.shared t)).mp (see_base w)
  have f:=mem_univ t
  rw [three Y.A Y.B Y.C Y.ne.symm Y.ac Y.bc] at f
  simp only [mem_insert,mem_singleton] at f
  rcases f with rfl|rfl|rfl
  · exact Y.diff (u.trans v)
  · exact Y.diff (Y.same.symm.trans (u.trans v))
  contradiction

theorem Sisters.locked (X:Stencil z i U) (Y:Stencil z l U) (e:Y.singleD=X.pairD) :
    (3:ℤ)^4 ∣ z (put i X.B.val)-z (put i X.A.val) := by
  have E:=(see_zero (X.shared X.A) (Y.shared Y.C)).mpr e
  have F:=(see_zero (X.shared X.A) (X.shared X.B)).mpr X.same
  let V:=z (put i X.A.val)
  let r:=readAt z 3 V l Y.C/(l-i)
  have g:=(hit_digit E r).mpr (div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne)).symm
  have L:=le_gap (put_lt i (val_lt X.A)) (dvd_sub_comm.mp F) r
  norm_num at L
  rw [h.filled X.ne.symm (h.ready X).symm (by decide) le_rfl (.inl rfl),
    load_step h.valid.lip,load_step h.valid.lip,h.last X Y X.A r e.symm,
    h.last X Y X.B r (X.same.trans e.symm),ite_eq_left g] at L
  have R:=le_gap (put_lt i (val_lt X.B)) F r
  norm_num at R
  rw [h.filled X.ne (h.ready X) (by decide) le_rfl (.inl rfl),
    load_step h.valid.lip,load_step h.valid.lip,h.last X Y X.A r e.symm,
    h.last X Y X.B r (X.same.trans e.symm),ite_eq_left g] at R
  have G:matchAt 3 3 0 r ((put l Y.C.val:ℤ)-put i X.B.val)
      (z (put l Y.C.val)-z (put i X.B.val)):=by
    by_contra v
    rw [ite_eq_right v] at L R
    omega
  have m:=(seen F E r).mp G
  have n:=(hit_digit E r).mp g
  have U':(3:ℤ)^3∣z (put i X.A.val)-V:=by simp [V]
  apply (see_zero U' F).mpr
  rw [show readAt z 3 V i X.A=0 by simp [V,readAt]]
  exact add_right_cancel (b:=r*(l-i)) (m.symm.trans (n.trans (zero_add _).symm))

#print axioms Sisters.locked

end Torus.Pencil.Trio
