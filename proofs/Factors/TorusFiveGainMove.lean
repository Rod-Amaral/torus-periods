import TorusFiveGainCascade
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {r i j k l:ZMod p} {c:ℤ}

variable {b:ℕ} {w:ℕ→ℤ}

theorem Cascade.translate (A:Cascade p a b z)
    (same:∀ x<p^(a+2*b), ∀ y<p^(a+2*b), z y-z x=w y-w x) :
    Cascade p a b w := by
  cases A with
  | stop => exact .stop
  | @step k z i fork next =>
    rw [show a+2*(k+1)=a+2*k+2 by omega] at same
    have H (j l:F) (x y:ℕ) (hx:x<p^(a+2*k)) (hy:y<p^(a+2*k)) :
        branch2 z i j y-branch2 z i l x = branch2 w i j y-branch2 w i l x :=
      same _ (put_lt i (put_lt l hx)) _ (put_lt i (put_lt j hy))
    have pos := Nat.pow_pos (prime p).pos (n:=a+2*k)
    refine .step (i:=i) ⟨?_,?_⟩ ?_
    · intro j x hx
      rw [Int.modEq_iff_dvd,←H j j x 0 hx pos]
      exact Int.modEq_iff_dvd.mp (fork.fixed j x hx)
    · intro j l ne
      rw [Int.modEq_iff_dvd,←H j l 0 0 pos pos]
      exact fun e => fork.diff j l ne (Int.modEq_iff_dvd.mpr e)
    intro j v S
    apply next j v
    intro x hx y hy
    rw [H j j x y hx hy,S _ hx _ hy]

theorem Pad.pop (i j:F) (x:ℕ) : put i (put j x)/(p^2)=x := by
  have lt : i.val+p*j.val<p^2 := put_lt i (show j.val<p^1 by simpa using j.val_lt)
  change (i.val+p*(j.val+p*x))/(p^2)=_
  rw [mul_add,←add_assoc,←mul_assoc p p x,←sq,Nat.add_mul_div_left _
    _ (Nat.pow_pos (prime p).pos),Nat.div_eq_of_lt lt,zero_add]

theorem Pad.cascade (C:Head p) (A:Cascade p a b z) :
    Cascade p a (b+1) (pack C z) := by
  refine .step (i:=0) ⟨fun j x _ => same_prefix C z 0 j x,
    fun j l ne => different C z 0 j l ne⟩ ?_
  intro j w s
  apply A.translate
  intro x hx y hy
  have e := s x hx y hy
  unfold branch2 pack at e
  have eq : digit p (put (0:F) (put j y))=digit p (put (0:F) (put j x)) :=
    Fin.ext (by rw [key,key])
  rw [eq,pop,pop,add_sub_add_left_eq_sub,←mul_sub] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)) e

#print axioms Pad.cascade
end Torus.Pencil
