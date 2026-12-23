import TorusFiveTritHeights
import TorusFiveFirstLeast
import TorusFiveInterleavePeriod

namespace Torus.BinaryThree
open Interleave Distribution
variable {a n T:ℕ}

theorem first_at (ha:0<a) : firstFull (2^a*3)=2^(2*a)*9 := by
  have pos:=corner_pos a
  have eq : corner a*2=2^(2*a)*9 := by
    rw [corner,mul_right_comm,←pow_succ,Nat.sub_add_cancel (by omega:1≤2*a)]
  rw [←eq]
  have F:=first_least (by have:=Nat.two_pow_pos a;omega : 1<2^a*3)
  refine le_antisymm (F.2 ⟨by positivity,(heights ha (by positivity)).mpr (.inl dvd_rfl)⟩) ?_
  rcases (heights ha F.1.1).mp F.1.2 with d|d
  · exact Nat.le_of_dvd F.1.1 d
  exact le_trans (by omega) (Nat.le_of_dvd F.1.1 d)

theorem peak_shift (ha:0<a) :
    MaxShift (2^a*3) 1 T ↔ 0<T ∧ 2^(2*a)*27∣T := by
  have pos:=corner_pos a
  have eq : corner a*6=2^(2*a)*27 := by
    rw [corner,show 6=2*3 by decide,←mul_assoc,mul_right_comm (2^(2*a-1)),←pow_succ,
      Nat.sub_add_cancel (by omega:1≤2*a),mul_assoc,show 9*3=27 by decide]
  rw [←eq,MaxShift]
  simp only [one_mul]
  constructor
  · rintro ⟨ht,step⟩
    have H (k:ℕ) (hk:0<k) : (corner a*2∣k ∨ corner a*3∣k) ↔
        (corner a*2∣k+T ∨ corner a*3∣k+T) := by
      rw [←heights ha hk,←heights ha (by omega),step _ hk]
    have d : corner a ∣ T := by
      have g:= (H (corner a*2) (by positivity)).mp (.inl dvd_rfl)
      apply (Nat.dvd_add_right (dvd_mul_right (corner a) 2)).mp
      exact g.elim (fun h => (dvd_mul_right _ _).trans h) (fun h => (dvd_mul_right _ _).trans h)
    obtain ⟨v,hv⟩:=d
    have f:=H (corner a*1) (by positivity)
    have g:=H (corner a*3) (by positivity)
    rw [hv,←Nat.mul_add] at f g
    simp only [Nat.mul_dvd_mul_iff_left pos] at f g
    rw [hv,Nat.mul_dvd_mul_iff_left pos]
    exact ⟨by omega,by omega⟩
  rintro ⟨ht,d⟩
  have two := (Nat.mul_dvd_mul_left (corner a) (by decide:2∣6)).trans d
  have three := (Nat.mul_dvd_mul_left (corner a) (by decide:3∣6)).trans d
  refine ⟨ht,fun k hk => ?_⟩
  rw [heights ha hk,heights ha (by omega),Nat.dvd_add_left two,Nat.dvd_add_left three]

theorem peak_least (ha:0<a) :
    IsLeast {T:ℕ | MaxShift (2^a*3) 1 T} (2^(2*a)*27) :=
  ⟨(peak_shift ha).mpr ⟨by positivity,dvd_rfl⟩,fun _ h =>
    Nat.le_of_dvd ((peak_shift ha).mp h).1 ((peak_shift ha).mp h).2⟩

#print axioms first_at
#print axioms peak_shift
#print axioms peak_least
end Torus.BinaryThree
