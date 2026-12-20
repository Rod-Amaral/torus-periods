import TorusFiveUniform
import TorusFiveOutside

/-! A determinant divisible by 25 gives one lifted direction when the first
    horizontal and vertical differences are units after removing the digit prefix. -/
namespace Torus.Five.Balanced
open Torus.Pencil Torus.Tree
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {x i j : I} {d : ℕ}

theorem ratio_two {u v w z b : ℤ} (un : (u:K) ≠ 0) (vn : (v:K) ≠ 0)
    (bn : (b:K) ≠ 0) (col : (25:ℤ) ∣ u*z-w*v) :
    ∃ t : I, ¬ 5 ∣ t.val ∧ b*v ≡ (t.val:ℤ)*u [ZMOD 25] ∧ b*z ≡ (t.val:ℤ)*w [ZMOD 25] := by
  obtain ⟨t,ht,eq⟩ := lift_ratio (v:=b*v) (s:=(b:K)*v/u) un
    (by rw [Int.cast_mul,div_mul_cancel₀ _ un])
  have nd : ¬ 5 ∣ t.val := fun d =>
    div_ne_zero (mul_ne_zero bn vn) un (ht.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr d))
  have e := eq.of_dvd (show (25:ℤ) ∣ 5^3 by decide)
  refine ⟨t,nd,e,?_⟩
  have n : ¬ (5:ℤ) ∣ u := fun h => un ((ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mpr h)
  obtain ⟨c,hc⟩ := inverse (p:=5) n 2
  change u*c ≡ 1 [ZMOD (25:ℤ)] at hc
  obtain ⟨p,hp⟩ := Int.modEq_iff_dvd.mp e
  obtain ⟨q,hq⟩ := col
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp hc
  apply Int.modEq_iff_dvd.mpr
  refine ⟨w*c*p - b*c*q + (t.val*w-b*z)*r,?_⟩
  linear_combination w*c*hp - b*c*hq + (t.val*w-b*z)*hr

theorem det_line (ht : Valid T) (small : d ≤ 3) (xi : x ≠ i) (xj : x ≠ j) (ij : i ≠ j)
    {u v w z b : ℤ} (un : (u:K) ≠ 0) (vn : (v:K) ≠ 0) (bn : (b:K) ≠ 0)
    (ui : (i.val:ℤ)-x.val ≡ 5*u [ZMOD 125])
    (uj : (j.val:ℤ)-x.val ≡ 5*w [ZMOD 125])
    (vi : ((T i).val:ℤ)-(T x).val ≡ 5^(d+1)*(b*v) [ZMOD 5^(3+d)])
    (vj : ((T j).val:ℤ)-(T x).val ≡ 5^(d+1)*(b*z) [ZMOD 5^(3+d)])
    (col : (25:ℤ) ∣ u*z-w*v) : False := by
  obtain ⟨t,nd,a,c⟩ := ratio_two un vn bn col
  have aux {X Y U V : ℤ} (e : X ≡ 5*U [ZMOD 125])
      (f : Y ≡ 5^(d+1)*(b*V) [ZMOD 5^(3+d)])
      (m : b*V ≡ (t.val:ℤ)*U [ZMOD 25]) : fits 5 3 d t.val X Y := by
    unfold fits
    norm_num only [Nat.cast_ofNat]
    apply f.trans
    have r : 5^(d+1)*(b*V) ≡ 5^(d+1)*(t.val*U) [ZMOD (5:ℤ)^(d+1)*25] :=
      Int.ModEq.mul_left' m
    rw [show (5:ℤ)^(3+d) = 5^(d+1)*25 by ring]
    apply r.trans
    rw [show (5:ℤ)^(d+1)*25 = 5^d*125 by ring,
      show (5:ℤ)^(d+1)*(t.val*U) = 5^d*((5*U)*t.val) by ring,mul_assoc _ (t.val:ℤ) X,
      mul_comm (t.val:ℤ) X]
    exact Int.ModEq.mul_left' (e.symm.mul_right _)
  exact ht.2 x i j xi xj ij ⟨d,Nat.lt_succ_iff.mpr small⟩ t (Or.inl nd)
    (aux ui vi a) (aux uj vj c)

#print axioms det_line
end Torus.Five.Balanced
