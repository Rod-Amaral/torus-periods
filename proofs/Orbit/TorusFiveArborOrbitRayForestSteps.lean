import TorusFiveArborOrbitRayForestPow
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {A:ℕ}

theorem chance_range (H:n≤h) (P:0<h):0≤chanceAt h n ∧ chanceAt h n≤(n:ℚ)/h:=by
  induction n with
  | zero=>simp [chanceAt]
  | succ n ih=>
    obtain ⟨V,W⟩:=ih (by omega)
    have J:0<(h:ℚ):=by exact_mod_cast P
    have L:((n:ℚ)+1)/h≤1:=(div_le_one J).mpr (by exact_mod_cast H)
    rw [add_div] at L
    have U:0≤1-(chanceAt h n+1/(h:ℚ)):=by linarith
    have B:1-(chanceAt h n+1/(h:ℚ))≤1:=sub_le_self _ (by positivity)
    have E:=(pow_le_pow_of_le_one U B (Nat.zero_le (h-1)))
    rw [pow_zero] at E
    rw [chanceAt,Nat.cast_succ,add_div]
    refine ⟨by positivity,add_le_add W ?_⟩
    exact (mul_le_of_le_one_right (by positivity) E)

theorem chance_inc (H:n+1≤h):chanceAt h n≤chanceAt h (n+1):=by
  have P:0<h:=by omega
  have J:0<(h:ℚ):=by exact_mod_cast P
  have L:((n:ℚ)+1)/h≤1:=(div_le_one J).mpr (by exact_mod_cast H)
  rw [add_div] at L
  have U:0≤1-(chanceAt h n+1/(h:ℚ)):=by
    linarith only [L,(chance_range (show n≤h by omega) P).2]
  rw [chanceAt]
  exact le_add_of_nonneg_right (by positivity)

theorem gain (A:ℕ) (H:2*(A+1)≤h) (N:n≤h) (W:chanceAt h n<(A:ℚ)/h):
    (n:ℚ)*(1/(h:ℚ))*(1/(2:ℚ)^(4*(A+1)))≤chanceAt h n:=by
  induction n with
  | zero=>simp [chanceAt]
  | succ n ih=>
    have L:=lt_of_le_of_lt (chance_inc N) W
    have J:=ih (by omega) L
    have E:1-((A+1:ℕ):ℚ)/h≤1-(chanceAt h n+1/(h:ℚ)):=by
      rw [Nat.cast_add,Nat.cast_one,add_div]
      linarith
    have K:=mul_le_mul_of_nonneg_left (power_lower (Nat.succ_pos A) H E)
      (show 0≤1/(h:ℚ) by positivity)
    rw [chanceAt,Nat.cast_succ]
    rw [add_mul,add_mul,one_mul]
    exact add_le_add J K

theorem chance_many (H:2*(A+1)≤h) (N:steps A≤h):
    (A:ℚ)/h≤chanceAt h (steps A):=by
  by_contra! L
  have E:=gain A H N L
  have U:0<(h:ℚ):=by exact_mod_cast (show 0<h by omega)
  apply L.not_ge
  apply le_trans _ E
  unfold steps
  push_cast
  apply le_of_eq
  field_simp

end
end Torus.Duplex.Forest
