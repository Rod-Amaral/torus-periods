import TorusFiveArborGainBlock
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

theorem gap27 (H:Feasible 3 3 (b+4) z):∃x<3^3,16≤waste 3 3 b z x:=by
  induction b generalizing z with
  | zero=>
    have F:=H.index_le (by decide)
    rw [three_cost] at F
    omega
  | succ b ih=>
    by_cases Q:Quiet 3 3 z
    · obtain ⟨x,hx,U⟩:=ih (H.cut Q)
      exact ⟨x,hx,U.trans (waste_shift H.lip Q hx b)⟩
    by_contra! L
    exact noNarrow ⟨H,Q,fun x hx=>Nat.le_of_lt_succ (L x hx)⟩

/-- At every width 3^A from 27 onward, some point has normalized gap at least 16/9. -/
theorem sixteen (H:Feasible 3 (a+3) (a+3+(b+1)) z):
    ∃x<3^(a+3),16*3^a≤waste 3 (a+3) b z x:=by
  induction a generalizing z with
  | zero=>
    rw [show 0+3+(b+1)=b+4 by omega] at H
    simpa using gap27 H
  | succ a ih=>
    rw [show a.succ+3+(b+1)=a+3+(b+1)+1 by omega] at H
    obtain ⟨x,hx,L⟩:=ih (H.restrict 0)
    refine ⟨put (0:T) x,put_lt 0 hx,?_⟩
    rw [pow_succ',mul_left_comm]
    exact (Nat.mul_le_mul_left 3 L).trans (waste_branch H.lip 0 (a+3) b x)

theorem normalized {A:ℕ} (a:3≤A) (H:Feasible 3 A (A+(b+1)) z):
    ∃x<3^A,16*3^(A-1)≤9*waste 3 A b z x:=by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le' a
  obtain ⟨x,hx,L⟩:=sixteen H
  refine ⟨x,hx,?_⟩
  rw [show t+3-1=t+2 by omega,pow_add,←mul_assoc]
  omega

#print axioms gap27
#print axioms sixteen
#print axioms normalized

end Torus.Pencil.Trio.Gain
