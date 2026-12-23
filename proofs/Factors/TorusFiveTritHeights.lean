import TorusFiveAxlePeriod
import TorusFiveTritFull

namespace Torus.BinaryThree
variable {a n u:ℕ}

def corner (a:ℕ) := 2^(2*a-1)*9

theorem need_nine (hu:0<u) (hn:0<n) (best:tau (u*3) n=2*(u*3)) : 9∣n := by
  rw [mul_comm u] at best
  have g:=tau_mul_upper (by decide:0<3) hn hu
  rw [best,show 2*(3*u)=u*(2*3) by ring] at g
  have eq:=le_antisymm (tau_bound 3 n) (Nat.le_of_mul_le_mul_left g hu)
  have per : IsPeriod 3 (period 3) := ⟨period_pos _,fun z hz => periodic _ z (by decide) hz⟩
  rw [BinaryCases.Six.period3] at per
  rw [per.reduce (by decide) hn] at eq
  obtain ⟨j,le,h⟩:= (Nat.dvd_prime_pow (m:=2) (i:=Nat.gcd n 9) Nat.prime_three).mp
    (Nat.gcd_dvd_right n 9 : Nat.gcd n 9 ∣ 3^2)
  rw [h] at eq
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · rw [pow_zero,one_column (by decide)] at eq
    omega
  · rw [pow_one,plane 3 Nat.prime_three (by decide)] at eq
    omega
  change 3^2∣n
  rw [←h];exact Nat.gcd_dvd_left n 9

theorem corner_pos (a:ℕ) : 0<corner a := by unfold corner;positivity

theorem necessary (ha:0<a) (hn:0<n) (best:tau (2^a*3) n=2*(2^a*3)) :
    corner a*2∣n ∨ corner a*3∣n := by
  have lo : corner a∣n := ((by decide:Nat.Coprime 2 9).pow_left _).mul_dvd_of_dvd_of_dvd
    (Interleave.needed ha (by decide) hn best) (need_nine (by positivity) hn best)
  obtain ⟨k,rfl⟩:=lo
  by_contra! h
  have c2 := Nat.prime_two.coprime_iff_not_dvd.mpr (fun d => h.1 (mul_dvd_mul_left _ d))
  have c3 := Nat.prime_three.coprime_iff_not_dvd.mpr (fun d => h.2 (mul_dvd_mul_left _ d))
  have co : Nat.Coprime (2^a*3*corner a) k :=
    ((c2.pow_left _).mul_left c3).mul_left ((c2.pow_left _).mul_left (c3.pow_left 2))
  have u := corner_pos a
  rw [strip _ _ _ (by positivity) u (Nat.pos_of_mul_pos_left hn) co] at best
  exact no_joint ha (best ▸ tau_spec (by positivity) u)

theorem doubled (ha:0<a) : tau (2^a*3) (corner a*2)=2*(2^a*3) := by
  rw [corner,mul_right_comm,←pow_succ,Nat.sub_add_cancel (by omega:1≤2*a),mul_comm _ 3,
    mul_comm _ 9]
  exact BinaryLift.full a ha

theorem tripled (ha:0<a) : tau (2^a*3) (corner a*3)=2*(2^a*3) := by
  rw [corner,mul_assoc]
  exact Interleave.ternary_full ha

theorem heights (ha:0<a) (hn:0<n) :
    HasSet (2^a*3) n (2*(2^a*3)) ↔ corner a*2∣n ∨ corner a*3∣n := by
  have hm:1<2^a*3 := by have:=Nat.two_pow_pos a;omega
  have u := tau_isGreatest hm hn
  have v := corner_pos a
  refine ⟨fun h => necessary ha hn ((tau_bound _ _).antisymm (u.2 h)),fun h => ?_⟩
  have e : tau (2^a*3) n=2*(2^a*3) := by
    refine le_antisymm (tau_bound _ _) ?_
    rcases h with d|d
    · exact (doubled ha).ge.trans (mono_height hm (by positivity) d)
    exact (tripled ha).ge.trans (mono_height hm (by positivity) d)
  exact e ▸ u.1

#print axioms need_nine
#print axioms necessary
#print axioms heights
end Torus.BinaryThree
