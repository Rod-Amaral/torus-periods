import TorusFiveArborLevelReserveRow
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem moreThanOne (three:p=3) (ha:2≤a)
    (H:Feasible p (a+2) (a+2+(B+1)) z) (R:Budget p (a+1) B (t+1) z)
    (v:Tint p (a+2) t z f) (M:Majority p (a+1) (f ∘ put i) V)
    (C:Solid p (a+1) (f ∘ put j) W) (ne:V≠W)
    {g:ℕ→Prop} [DecidablePred g] (cond:∀u<p^(a+2),f u≠W → g u):
    p^(a+1)<((range (p^(a+2))).filter g).card:=by
  subst p
  have Q:=(heavySplit H v M C ne).2
  have HH:=H
  rw [show a+2+(B+1)=a+1+(B+1)+1 by omega] at HH
  obtain ⟨x,hx,L⟩:=Trio.Gain.normalized (by omega:3≤a+1) (HH.restrict j)
  rw [Nat.add_sub_cancel] at L
  have T:=R.row H (tintPre v) Q hx
  have U:=crossBound (i:=j) (g:=g) v hx (fun u hu n=>cond u hu
    (fun e=>n (e.trans (C x hx).symm)))
  rw [show a+1+1=a+2 by omega] at U
  rw [pow_succ'] at T ⊢
  have:=Nat.pow_pos (by decide:0<3) (n:=a)
  omega

theorem anotherMove (three:p=3) (ha:2≤a)
    (H:Feasible p (a+2) (a+2+(B+1)) z) (R:Budget p (a+1) B (t+1) z)
    (v:Tint p (a+2) t z f) (M:Majority p (a+1) (f ∘ put i) V)
    (C:Solid p (a+1) (f ∘ put j) W) (ne:V≠W):
    ∃l:F,l≠i ∧ ∃x<p^(a+1),f (put l x)≠W:=by
  by_contra! h
  have P:=moreThanOne three ha H R v M C ne
    (g:=fun x=>f x≠W) (fun _ _ g=>g)
  rw [card_filter,sum_digits,sum_eq_single_of_mem i (mem_univ i)] at P
  · have L:=sum_le_card_nsmul (range (p^(a+1))) (fun x=>if f (put i x)≠W then 1 else 0)
      (1:ℕ) (fun x _=>by split <;> omega)
    rw [card_range,smul_eq_mul,mul_one] at L
    exact P.not_ge L
  · intro l _ li
    apply sum_eq_zero
    intro x hx
    simp [h l li x (mem_range.mp hx)]

#print axioms anotherMove

end Depth

end Torus.Pencil.Arbor
