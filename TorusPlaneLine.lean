import TorusCRT
import Mathlib.Algebra.Field.ZMod

/-! On a square torus of prime order the vanishing determinant condition
is also sufficient for collinearity. -/

namespace Torus

theorem plane_line {p : ℕ} (hp : p.Prime) (A B C : Point) :
    Line p p A B C ↔
      ((B.1 : ZMod p) - A.1)*((C.2 : ZMod p) - A.2) =
      ((B.2 : ZMod p) - A.2)*((C.1 : ZMod p) - A.1) := by
  let : Fact p.Prime := ⟨hp⟩
  have lift (x y z w : ZMod p) (e : x*w = y*z) :
      ∃ i j u v : ZMod p, x = i*u ∧ y = i*v ∧ z = j*u ∧ w = j*v := by
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · exact ⟨0,1,z,w,by simp [hx],by simp [hy],by simp,by simp⟩
      · have hz : z = 0 := (mul_eq_zero.mp (show y*z = 0 by rw [← e,hx,zero_mul])).resolve_left hy
        exact ⟨y,w,0,1,by simp [hx],by simp,by simp [hz],by simp⟩
    · refine ⟨1,z/x,x,y,by simp,by simp,(div_mul_cancel₀ z hx).symm,?_⟩
      rw [div_mul_eq_mul_div,eq_div_iff hx,mul_comm w, e,mul_comm]
  unfold Line
  simp only [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul]
  constructor
  · rintro ⟨i,j,u,v,hx,hy,hz,hw⟩
    rw [hx,hy,hz,hw]
    ring
  · intro e
    obtain ⟨i,j,u,v,h⟩ := lift _ _ _ _ e
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective j
    obtain ⟨c,rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨d,rfl⟩ := ZMod.intCast_surjective v
    exact ⟨a,b,c,d,h⟩

end Torus
