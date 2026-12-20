import TorusFiveBinaryExact

/-! A six-point cap on the 3 by 9 torus has six distinct images mod 3. -/
namespace Torus.BinaryCases.Six
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {A B C : Point}

theorem mixed (e : xy 3 A = xy 3 B) (diff : (C.2 : ZMod 3) ≠ A.2) : Line 3 9 A B C := by
  let t := ((C.1 : ZMod 3) - A.1)/((C.2 : ZMod 3) - A.2)
  obtain ⟨u,hu⟩ := ZMod.intCast_surjective t
  refine ⟨B.2-A.2,C.2-A.2,u,1,?_,by rw [mul_one],?_,by rw [mul_one]⟩
  · rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub]
    have x : (A.1 : ZMod 3) = B.1 := congrArg Prod.fst e
    have y : (A.2 : ZMod 3) = B.2 := congrArg Prod.snd e
    rw [x,y,sub_self,sub_self,zero_mul]
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,hu]
  exact (mul_div_cancel₀ _ (sub_ne_zero.mpr diff)).symm

def shrink (A : Point) : Point := (A.1,A.2/3)

theorem restore (b : (B.2 : ZMod 3) = A.2) (c : (C.2 : ZMod 3) = A.2)
    (h : Line 3 3 (shrink A) (shrink B) (shrink C)) : Line 3 9 A B C := by
  obtain ⟨i,j,u,v,hx,hy,hz,hw⟩ := h
  have move {t : ℤ} {P : Point} (e : (P.2 : ZMod 3) = A.2)
      (ey : (shrink P).2 - (shrink A).2 ≡ t*v [ZMOD (3:ℕ)]) :
      P.2-A.2 ≡ t*(3*v) [ZMOD (9:ℕ)] := by
    have hm := (ZMod.intCast_eq_intCast_iff ..).mp e
    have d : P.2-A.2 = 3*(P.2/3-A.2/3) := by
      have t1 := Int.emod_add_mul_ediv P.2 3
      rw [show P.2%3 = A.2%3 from hm] at t1
      linear_combination Int.emod_add_mul_ediv A.2 3 - t1
    rw [d,mul_left_comm t]
    exact ey.mul_left' (c:=3)
  exact ⟨i,j,u,3*v,hx,move b hy,hz,move c hw⟩

theorem distinct {f : Fin 6 → Point} (h : Cap 3 9 f) :
    Function.Injective (fun i => xy 3 (f i)) := by
  intro i j e
  by_contra ne
  have same (k) : ((f k).2 : ZMod 3) = (f i).2 := by
    by_cases ki : k = i
    · rw [ki]
    by_cases kj : k = j
    · rw [kj]; exact congrArg Prod.snd e.symm
    by_contra diff
    exact h _ _ _ ne (Ne.symm ki) (Ne.symm kj) (mixed e diff)
  have reduced : HasCap 3 3 6 := by
    refine ⟨fun k => shrink (f k),fun a b c ab ac bc hc => ?_⟩
    exact h _ _ _ ab ac bc (restore ((same b).trans (same a).symm)
      ((same c).trans (same a).symm) hc)
  have bad := (le_tau (by decide : 0 < 3) reduced).trans
    (plane_upper _ (by decide : Nat.Prime 3) (by decide))
  omega

#print axioms distinct
end Torus.BinaryCases.Six
