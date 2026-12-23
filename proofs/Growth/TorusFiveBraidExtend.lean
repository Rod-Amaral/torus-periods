import TorusFiveBraidRays

namespace Torus.Paired.Braid
open Finset Tall Shear
open scoped Classical
variable {a p n : ℕ} [Fact p.Prime] (B : Board a p n)

def MaxDir (a:ℕ) (D:Point) := short a D ∨ ∃ t:ℤ, D=(t,1)

theorem represents (ha:1≤a) (d e:ℤ) :
    (∃ t:ℤ, Agree (a+1) d (t*e)) ∨
    (∃ k u, Beam a k u ∧ Agree (a+1+k) e (2^k*u*d)) := by
  by_cases zero:Agree (a+1) 0 d
  · exact Or.inl ⟨0,by rw [zero_mul]; exact zero.symm⟩
  obtain ⟨j,hj,dj,nd⟩ := first_diff zero
  by_cases div:Agree (j+1) 0 e
  · right
    simp only [Agree,Int.modEq_iff_dvd,sub_zero] at dj nd div
    exact beam_exists ha hj dj nd div
  obtain ⟨l,hl,el,ne⟩ := first_diff div
  obtain ⟨t,eq⟩:=solve_long (show l<a+1 by omega) el ne (down dj hl)
  left
  exact ⟨t,by simpa [Agree,Int.modEq_iff_dvd,dvd_sub_comm] using eq⟩

theorem extend (ha:1≤a) (d e:ℤ) :
    ∃ D, MaxDir a D ∧ ∀ P Q, OnRay (W a) (H a) P Q (d,e) → OnRay (W a) (H a) P Q D := by
  rcases represents ha d e with ⟨t,h⟩|⟨k,u,beam,h⟩
  · refine ⟨(t,1),Or.inr ⟨t,rfl⟩,?_⟩
    rintro P Q ⟨m,X,Y⟩
    simp only [H,W,Nat.cast_pow,Nat.cast_ofNat] at X Y ⊢
    refine ⟨Q.2-P.2,?_,by simp⟩
    have H' := (down (show Agree (a+1+a) _ _ from Y) (by omega : a+1≤a+1+a)).mul_right t
    rw [mul_assoc,mul_comm e t] at H'
    exact X.trans ((h.mul_left m).trans H'.symm)
  obtain ⟨D,s,b⟩:=beam.exists
  refine ⟨D,Or.inl s,?_⟩
  rintro P Q ⟨m,X,Y⟩
  simp only [H,W,Nat.cast_pow,Nat.cast_ofNat] at X Y
  rw [b,stripe_iff]
  have low := down (show Agree (a+1+a) _ _ from Y) (show a+1+k≤a+1+a by have:=beam.2.1;omega)
  have both:=low.trans (h.mul_left m)
  rw [mul_left_comm m] at both
  rw [mul_assoc (2^k)] at both ⊢
  exact both.trans (scale k (X.symm.mul_left u))

#print axioms extend
end Torus.Paired.Braid
