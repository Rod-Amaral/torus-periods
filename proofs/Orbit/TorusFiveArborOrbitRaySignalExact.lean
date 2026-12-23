import TorusFiveArborOrbitRaySignalTransfer
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem recover (hm:1<m) (H:Repeats m T):SetPeriod m T:=by
  induction m using Nat.strong_induction_on generalizing T with
  | ind m ih=>
    apply recover_prior hm H
    intro r v R V C E
    by_cases U:r=1
    · subst r
      exact ⟨H.1,fun k hk=>by rw [one_width (Nat.add_pos_left hk _),one_width hk]⟩
    have X:1<r:=by omega
    have W:r<m:=by
      have :=Nat.mul_lt_mul_of_pos_left V R
      rwa [mul_one,←E] at this
    have L:=descend X (by omega:0<v) C (by rwa [←E]:Repeats (r*v) T)
    exact shrink X C H.1 ((setPeriod_iff X).mp (ih r W X L))

theorem indicator_iff (hm:1<m):Repeats m T ↔ SetPeriod m T:=
  ⟨recover hm,fun H=>of_full ((setPeriod_iff hm).mp H)⟩

theorem indicator_least (hm:1<m):
    IsLeast {r|Repeats m r} (exactFormula m) ∧ ∀r,Repeats m r ↔ 0<r ∧ exactFormula m∣r:=by
  have E (r:ℕ):Repeats m r ↔ 0<r ∧ exactFormula m∣r:=
    (indicator_iff hm).trans (period_iff_formula_dvd hm)
  exact ⟨⟨of_full (formula_period _ hm).1.1,fun r h=>Nat.le_of_dvd h.1 ((E r).mp h).2⟩,E⟩

end Torus.Indicator
