import TorusFiveArborRealCases
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

theorem line_two (U:Local m u) (x y:ℤ):
    ∃t c:ℤ,u x≡t*x+c [ZMOD m] ∧ u y≡t*y+c [ZMOD m]:=by
  let a:=y-x
  have K:Int.gcd a m∣m:=by exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a m)
  have D:x≡y [ZMOD ↑(Int.gcd a m)]:=Int.modEq_iff_dvd.mpr (Int.gcd_dvd_left a m)
  obtain ⟨b,B⟩:=Int.modEq_iff_dvd.mp (U _ K _ _ D)
  rw [Int.gcd_eq_gcd_ab] at B
  refine ⟨a.gcdA m*b,u x-a.gcdA m*b*x,by rw [add_sub_cancel],?_⟩
  rw [Int.modEq_iff_dvd]
  refine ⟨-a.gcdB m*b,?_⟩
  unfold a at *
  linear_combination -B

theorem divisor_chain (hp:p.Prime) (D:d∣p^a) (B:b∣p^a):d∣b ∨ b∣d:=by
  obtain ⟨i,_,rfl⟩:=(Nat.dvd_prime_pow hp).mp D
  obtain ⟨j,_,rfl⟩:=(Nat.dvd_prime_pow hp).mp B
  rcases le_total i j with E|E
  · exact Or.inl (pow_dvd_pow _ E)
  exact Or.inr (pow_dvd_pow _ E)

def gate (m:ℕ) (u:ℤ→ℤ) (t α β x:ℤ):Prop:=
  ∀d:ℕ,d∣m → u x≡t*x+β [ZMOD d] → α≡β [ZMOD d]

theorem gate_eq (hp:p.Prime) (U:Local (p^a) u) (D:b∣p^a)
    (Q:x≡y [ZMOD b]) (N:¬α≡β [ZMOD b]):
    gate (p^a) u t α β x ↔ gate (p^a) u t α β y:=by
  have B {x y:ℤ} (Q:x≡y [ZMOD b]) (G:gate (p^a) u t α β x):
      gate (p^a) u t α β y:=by
    intro d T W
    have R:u x≡t*x+β [ZMOD b] → False:=fun H=>N (G _ D H)
    have E:u x≡u y [ZMOD b]:=U _ D _ _ Q
    have L:t*y+β≡t*x+β [ZMOD b]:=(Q.symm.mul_left t).add_right _
    rcases divisor_chain hp T D with V|V
    · have M:=Int.natCast_dvd_natCast.mpr V
      exact G _ T ((E.of_dvd M).trans (W.trans (L.of_dvd M)))
    exact (R (E.trans ((W.of_dvd (Int.natCast_dvd_natCast.mpr V)).trans L))).elim
  exact ⟨B Q,B Q.symm⟩

end Crossing

end Torus.Projection.Energy.Fill
