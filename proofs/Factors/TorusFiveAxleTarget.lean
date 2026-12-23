import TorusFiveAxleBarred
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem solve_odd {b c t:ℤ} (hb:¬2∣b) (e:4∣t*b-c) : 4∣t-c*b := by
  have f:b≡1 [ZMOD 4] ∨ b≡-1 [ZMOD 4] := by simp only [Int.modEq_iff_dvd];omega
  rcases f with w|w <;> have x := Int.modEq_iff_dvd.mp (w.mul_left t) <;>
    have y := Int.modEq_iff_dvd.mp (w.mul_left c) <;> simp only [mul_one,mul_neg_one] at x y <;> omega

variable {R S:ZMod 2} (h:Origin a n z f A i l R S)
include h

theorem Origin.target (hx:x<2^(a+2)) (hy:y<2^(a+1))
    (p:partner 2 (a+3) 1 t z (put l x) (put i (put R y))) :
    (4:ℤ)∣(t:ℤ)-barred i l R z x := by
  have q: (8:ℤ) ∣ 2*t*((put i (put R y):ℤ)-put l x)-(z (put i (put R y))-z (put l x)) :=
    Int.modEq_iff_dvd.mp (p.2.of_dvd (pow_dvd_pow (2:ℤ) (by omega:3≤a+3+1)))
  have st := h.steady R hy
  have ev := (h.gap hx (by positivity)).1
  norm_num at ev
  have m : (4:ℤ) ∣ ((put i (put R y):ℤ)-put l x)-((put i (put R 0):ℤ)-put l x) := by
    rw [sub_sub_sub_cancel_right,dx,dx]
    exact mul_dvd_mul_left (2:ℤ) (dvd_mul_right _ _)
  have e := dvd_mul_of_dvd_right m (t:ℤ)
  rw [mul_sub] at e
  rw [mul_assoc] at q
  exact solve_odd (odd_diff h.li x (put R 0)) (by omega)

theorem Origin.hit (hx:x<2^(a+2)) (hy:y<2^(a+1)) :
    ∃ t:ℕ, t<2^(a+3) ∧ (t:ZMod 2)≠0 ∧ partner 2 (a+3) 1 t z (put l x) (put i (put R y)) ∧
      (4:ℤ)∣(t:ℤ)-barred i l R z x := by
  have he : Exact 2 0 ((put i (put R y):ℤ)-put l x) :=
    ⟨by simp,odd_diff h.li _ _⟩
  have hm := (match_two h.li.symm 1 x (put R y) _).mpr (h.gap hx hy)
  have count:=hits_class (a:=a+3) (by omega:0<a+3) he hm
  rw [←card_filter] at count
  obtain ⟨t,ht⟩:=card_pos.mp (by rw [count];decide)
  have g := (mem_filter.mp ht).2
  have p : partner 2 (a+3) 1 t z (put l x) (put i (put R y)) :=
    ⟨by intro e;apply he.2;rw [e];simp,g⟩
  exact ⟨t,mem_range.mp (mem_filter.mp ht).1,
    (match_res (by omega:0<a+3) he hm g).symm ▸ one_ne_zero,p,h.target hx hy p⟩

#print axioms Origin.hit
end Torus.Pencil
