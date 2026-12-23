import TorusFiveArborTrailFin
namespace Torus.Compression.Pivot.Majority.Rays.Fan
open Finset Torus.PrimeBudget
open scoped Classical

variable {ι:Type} {p n m t d a b h k : ℕ} {F G:ι→ℤ} {E:Finset ι}
variable {u v w:ι}


theorem scale (P:p.Prime) (D:h≤m) (t:ℕ) :
    h*(p-1)*(t+1)+p≤p*(bill p m t+p^h) := by
  induction h generalizing m t with
  | zero =>
    simp only [zero_mul,zero_add,pow_zero]
    exact Nat.le_mul_of_pos_right _ (by omega)
  | succ h ih =>
    obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
    have C:=Nat.mul_le_mul_left p (ih (Nat.le_of_succ_le_succ D) (t/p))
    have R:t+1≤p*(t/p+1):=by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul P.pos).mp (Nat.lt_succ_self _)
    let q:=p-1
    have B:p=q+1:=(Nat.sub_add_cancel P.pos).symm
    rw [bill,pow_succ']
    calc
      _≤ (h+1)*(p-1)*(p*(t/p+1))+p:=Nat.add_le_add_right (Nat.mul_le_mul_left _ R) _
      _≤ _ := by
        change p*(h*q*(t/p+1)+p)≤_ at C
        change (h+1)*q*(p*(t/p+1))+p≤p*(q*(t/p)+p*bill p m (t/p)+p*p^h)
        nlinarith [congrArg (fun x:ℕ=>p*x) B]

theorem Clear.density (C:Clear p m F G E) (P:p.Prime) (Q:Follows p m F G E)
    (D:h≤m) : (p+h*(p-1))*E.card≤p*(p^m+p^h) := by
  by_cases Z:E.card=0
  · simp [Z]
  have N:E.card-1<E.card:=by omega
  have B:=Nat.mul_le_mul_left p (C.toll P Q N)
  have V:=scale P D (E.card-1)
  have Y:E.card-1+1=E.card:=by omega
  rw [Y] at V
  nlinarith [congrArg (fun x:ℕ=>p*x) Y]

end Torus.Compression.Pivot.Majority.Rays.Fan
