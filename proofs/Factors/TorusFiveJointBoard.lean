import TorusFiveJointStep
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}

structure Board (q a:ℕ) (A B C:ℕ×ℕ) : Prop where
  grid : Sheet q a A B C
  x : A.1<q^a
  y : B.1<q^a
  z : C.1<q^a
  ab : A≠B
  ac : A≠C
  bc : B≠C

theorem Board.rotate (H:Board q a A B C) : Board q a B C A :=
  ⟨H.grid.rotate,H.y,H.z,H.x,H.bc,H.ab.symm,H.ac.symm⟩

theorem common.chain (w:common q k A B) (v:common q k A C) : common q k B C := by
  constructor
  · simpa only [sub_sub_sub_cancel_right] using dvd_sub v.1 w.1
  simpa only [sub_sub_sub_cancel_right] using dvd_sub v.2 w.2

theorem common.ne (w:common q 1 A B) (ne:A≠B) : tail q A ≠ tail q B := by
  intro e
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  simp only [tail] at x y
  have eq {x y:ℕ} (a:x%q=y%q) (b:x/q=y/q) : x=y := by
    calc
      x = x%q+q*(x/q) := (Nat.mod_add_div x q).symm
      _ = y%q+q*(y/q) := by rw [a,b]
      _ = y := Nat.mod_add_div y q
  exact ne (Prod.ext (eq w.low.1 x) (eq w.low.2 y))

theorem Board.down (hq:0<q) (H:Board q a A B C) (v:common q 1 A B) (w:common q 1 A C) :
    Board q (a-1) (tail q A) (tail q B) (tail q C) := by
  have f {x:ℕ} (hx:x<q^a) : x/q<q^(a-1) := by
    rw [Nat.div_lt_iff_lt_mul hq,←pow_succ]
    exact hx.trans_le (Nat.pow_le_pow_right hq (by omega))
  exact ⟨H.grid.down hq v w,f H.x,f H.y,f H.z,v.ne H.ab,w.ne H.ac,(v.chain w).ne H.bc⟩

theorem Board.read (hq:q.Prime) (odd:2<q) (H:Board q a A B C) (T:Trace q b A B C) :
    common q b A B ∧ common q b A C := by
  induction b generalizing a A B C with
  | zero => simp [common]
  | succ b ih =>
    obtain ⟨v,w⟩ := H.grid.sync hq odd H.x H.y H.z H.ab H.ac H.bc T
    obtain ⟨s,t⟩ := ih (H.down hq.pos v w) (T.down hq.pos v w)
    exact ⟨common.back hq.pos v.low.1 v.low.2 s,common.back hq.pos w.low.1 w.low.2 t⟩

theorem Board.vanish (hq:q.Prime) (odd:2<q) (H:Board q a A B C)
    (e:A.2=B.2) (f:A.2=C.2) : False := by
  apply H.ab
  have v : common q a A B := (H.read (b:=a) hq odd (by simp [Trace,area,←e,←f])).1
  exact Prod.ext ((mod_nat.mp v.1).eq_of_lt_of_lt H.x H.y) e

#print axioms Board.read
#print axioms Board.vanish
end Torus.PairCode
