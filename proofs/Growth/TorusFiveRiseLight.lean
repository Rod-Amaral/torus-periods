import TorusFiveRiseTail
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}


theorem Shortfall.live_prefix (odd:2<p) (h:Feasible p (a+2) (a+2+(b+1)) z)
    (low:¬Shortfall p (a+1) b (p+(p+1)) z)
    (live:¬Quiet p (a+2) z) : Prefix p (a+2) a z := by
  induction a generalizing z with
  | zero=>intro x hx y hy; simp
  | succ a ih=>
    rw [show a.succ+2+(b+1)=a+2+(b+1)+1 by omega] at h
    have flat:¬Active (root p z):=by
      intro act
      obtain ⟨i,l,li,e⟩:=h.duplicate odd
      exact low (Shortfall.active h act li e ((h.restrict i).short2 odd))
    have L (i:F) : ¬Quiet p (a+2) (child z i):=by
      intro q
      exact low (Shortfall.exit h live flat q ((h.restrict i).short2 odd))
    exact h.live_join flat L (fun i=>ih (h.restrict i)
      (fun w=>low (w.down h.lip)) (L i))

theorem Shortfall.prefix (odd:2<p) (h:Feasible p (a+2) (a+2+(b+1)) z)
    (low:¬Shortfall p (a+1) b (p+(p+1)) z) : Prefix p (a+2) a z := by
  induction b generalizing z with
  | zero=>have:=h.level_one odd;omega
  | succ b ih=>
    by_cases q:Quiet p (a+2) z
    · have f:=ih (h.cut q) (fun w=>low (w.restore h.lip q))
      intro x hx y hy
      rw [cut_diff h.lip q hx hy]
      exact dvd_mul_of_dvd_right (f _ hx _ hy) _
    exact live_prefix odd h low q

theorem Shortfall.plus (odd:2<p) (h:Feasible p (a+2) (a+2+(b+1)) z)
    (low:¬Shortfall p (a+1) b (p+(p+1)) z)
    (q:Quiet p (a+2) z) : Prefix p (a+2) (a+1) z := by
  cases b with
  | zero=>have:=h.level_one odd;omega
  | succ b=>
    have f:=Shortfall.prefix odd (h.cut q) (fun w=>low (w.restore h.lip q))
    intro x hx y hy
    rw [cut_diff h.lip q hx hy,pow_succ']
    exact mul_dvd_mul_left _ (f _ hx _ hy)

#print axioms Shortfall.prefix
#print axioms Shortfall.plus

end Torus.Pencil
