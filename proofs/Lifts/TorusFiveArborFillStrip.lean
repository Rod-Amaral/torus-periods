import TorusFiveArborFillScale
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


theorem Works.strip (R:0<r) (M:0<m) (A:Works (r*m) k d) : Works m k d:=by
  intro α f V H L
  have K:=larger_size R m k V
  have G:=H.2
  have B:Bound (r*m) k (larger r k f) (addColumns r m k V):=by
    intro t c
    by_cases D:(r:ℤ)∣c
    · obtain ⟨z,rfl⟩:=D
      rw [inside R M]
      exact H.1 t z
    exact (outside R M _ t D).le
  obtain ⟨P,J⟩:=A _ _ _ ⟨B,by omega⟩ (by omega)
  have D (t:ℤ):(r:ℤ)∣P.1-t*P.2:=by
    by_contra Z
    have I:=J t (P.1-t*P.2) (by simp [Pass])
    rw [outside R M _ _ Z] at I
    omega
  have X:(r:ℤ)∣P.1:=by simpa using D 0
  have Y:(r:ℤ)∣P.2:=by simpa using dvd_sub X (D 1)
  obtain ⟨x,U⟩:=X
  obtain ⟨y,T⟩:=Y
  have E:P=scale r (x,y):=Prod.ext U T
  rw [E] at J
  refine ⟨(x,y),?_⟩
  intro t c W
  rw [←inside R M k]
  exact J t _ ((scale_pass R).mpr W)

theorem Works.restrict (M:0<m) (A:Works m k d) (D:n∣m) : Works n k d:=by
  obtain ⟨r,rfl⟩:=D
  rw [mul_comm n] at A
  exact A.strip (Nat.pos_of_ne_zero (by intro Z;rw [Z,mul_zero] at M;omega))
    (Nat.pos_of_ne_zero (by intro Z;rw [Z,zero_mul] at M;omega))

theorem Works.lower (A:Works m k d) (D:b≤d) : Works m k b:=
  fun _ _ _ H=>A _ _ _ ⟨H.1,H.2.trans (Nat.add_le_add_left D _)⟩

theorem Works.non_linear (M:0<m) (A:Works m k d) (H:Abundant m k d f V)
    {u:ℤ→ℤ} (L:Local m u) : (pick m u f V).card≤k:=by
  obtain ⟨_,_,_,_,_,P⟩:=A.finish M H
  exact Nat.le.intro (P.every M L)

end Torus.Projection.Energy.Fill
