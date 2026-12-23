import TorusFiveThirdAcross
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

variable (P:Board A N Z (a+1) n z)
    (h:Duo A N Z (a+1) n (child z i) j k t)
    (ext:∀l:T,l≠i→Prefix 3 (a+6) 3 (child z l))
include P h ext

theorem Board.matches (li:l≠i) (hd:d≤3) :
    z (put l 0)≡z (put i (tip j k 0)) [ZMOD (3:ℤ)^(d+1)]:=by
  induction d with
  | zero=>
    exact Int.modEq_iff_dvd.mpr ((P.pre.lower (by decide:1≤2)) _ (put_lt l (Nat.pow_pos (prime 3).pos))
      _ (put_lt i (put_lt j (put_lt k (Nat.pow_pos (prime 3).pos)))))
  | succ d ih=>
    refine P.ok.match_large (P.win l).live (by omega) ((ext l li).lower hd)
      (S:={j+1,j-1}) (by simp [(by decide:∀j:T,j+1≠j-1) j]) ?_
      li.symm (ih (by omega))
    intro u hu y hy
    have uj:u≠j:=by
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl <;>simp
    have g:=h.fixed u uj hy
    rw [Int.modEq_iff_dvd,dy P.ok.lip,pow_succ']
    exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp (g.of_dvd (pow_dvd_pow _ (by omega))))

theorem Board.empty (hx:x<3^(a+4)) (hd:d≤3) (nr:r≠0) :
    cross (a+6) d r z i (tip j k x)=0:=by
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro y hy
  apply ite_eq_right
  rintro ⟨li,m⟩
  have g:z (put i (tip j k x))≡z (put i (tip j k 0)) [ZMOD (3:ℤ)^(d+1)]:=by
    rw [Int.modEq_iff_dvd,dy P.ok.lip,pow_succ']
    exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp
      ((h.win.share h.active h.ne h.same k (.inl rfl) hx).of_dvd (pow_dvd_pow _ (by omega))))
  have w:=((ext l li).lower hd).mod_put P.ok.lip (Nat.pow_pos (prime 3).pos) (mem_range.mp hy)
  exact (match_fixed nr li m).2 (Int.modEq_iff_dvd.mp
    (g.trans ((P.matches h ext li hd).symm.trans w)))

theorem Board.cash (hx:x<3^(a+4)) (hd:d+1≤3) (nr:r≠0) :
    load (a+7) (d+1) r z (put i (tip j k x))=
       27*load (a+4) d r (kernelRow (a+1) z i j k) x:=by
  rw [load_step P.ok.lip,P.empty h ext hx hd nr,zero_add]
  unfold tip kernelRow
  rw [h.cash hx nr (by omega)]
  ring

#print axioms Board.cash

end Torus.Pencil.Trio.Deeper
