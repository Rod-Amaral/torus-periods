import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace Torus.Duplex.Ridge.Palette
open Filter

theorem short_prime (d:ℕ) (D:0<d):∃L:ℕ,∀x:ℕ,L≤x→∃p:ℕ,p.Prime ∧ x<p ∧ d*(p-x)≤x:=by
  have E:(0:ℝ)<d:=by exact_mod_cast D
  have H:∀ᶠ x:ℕ in atTop,∃p:ℕ,p.Prime ∧ (x:ℝ)<p ∧
      (p:ℝ)≤(1+1/d)*x:=
    tendsto_natCast_atTop_atTop.eventually
      (Nat.eventually_exists_prime_mem_Ioc (one_div_pos.mpr E))
  obtain ⟨L,Q⟩:=eventually_atTop.mp H
  refine ⟨L,fun x B=>?_⟩
  obtain ⟨p,P,U,V⟩:=Q x B
  have Z:x<p:=by exact_mod_cast U
  refine ⟨p,P,Z,?_⟩
  have R:(d:ℝ)*(p-(x:ℝ))≤x:=by
    field_simp at V
    nlinarith
  exact_mod_cast (show (d:ℝ)*↑(p-x:ℕ)≤x by rwa [Nat.cast_sub Z.le])
end Torus.Duplex.Ridge.Palette
