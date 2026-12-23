import TorusFivePairedApart

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u : ℤ} {D P : Point} {t : ZMod p}

theorem bit_product {x : ℤ} (no : ¬(2:ℤ)^(a+1)∣x) : ∃ d : ℤ, Agree (a+1) (2^a) (d*x) := by
  induction a with
  | zero =>
    refine ⟨1,?_⟩
    simp only [Agree,Int.modEq_iff_dvd,pow_zero,one_mul] at *
    omega
  | succ a ih =>
    by_cases h : (2:ℤ)^(a+1)∣x
    · obtain ⟨w,rfl⟩ := h
      have n : ¬2∣w := by
        intro e
        apply no
        rw [pow_succ 2 (a+1)]
        exact mul_dvd_mul (dvd_refl _) e
      refine ⟨1,?_⟩
      rw [Agree,Int.modEq_iff_dvd,one_mul,←mul_sub_one,pow_succ (2:ℤ) (a+1)]
      exact mul_dvd_mul (dvd_refl _) (by omega)
    obtain ⟨d,e⟩ := ih h
    refine ⟨2*d,?_⟩
    rw [Agree,pow_succ' (2:ℤ) (a+1),pow_succ' (2:ℤ) a,mul_assoc]
    simpa only [pow_succ' (2:ℤ) a] using (e.mul_left' :
        2*2^a ≡ 2*(d*x) [ZMOD 2*2^(a+1)])

theorem adjust (beam : Beam a k u) {x : ℤ} (nx : ¬(2:ℤ)^(a+1)∣x)
    (less : ¬(2:ℤ)^a∣x ∨ k=a) :
    ∃ d : ℤ, Beam a k (u+d) ∧ Agree (a+1) (2^a) (d*x) := by
  rcases less with lt|eq
  · cases a with
    | zero => simp at lt
    | succ a =>
      obtain ⟨d,e⟩ := bit_product lt
      refine ⟨2*d,⟨beam.1,beam.2.1,?_⟩,?_⟩
      · rcases beam.2.2 with odd|r
        · exact Or.inl (by omega)
        exact Or.inr r
      rw [Agree,pow_succ' (2:ℤ) (a+1),pow_succ' (2:ℤ) a,mul_assoc]
      simpa only [pow_succ' (2:ℤ) a] using (e.mul_left' :
        2*2^a ≡ 2*(d*x) [ZMOD 2*2^(a+1)])
  obtain ⟨d,e⟩ := bit_product nx
  exact ⟨d,⟨beam.1,beam.2.1,Or.inr eq⟩,e⟩

theorem Flat.twins (base : Flat B z t (a+k)) (h : Range a p) (beam : Beam a k u)
    (f : Column B z b F) (g : Column B z c G) (ne : ¬Agree (a+1) b c)
    (near : Agree (a+k) (stripe k u (B.f (F t))) (stripe k u (B.f (G t)))) :
    Agree a b c ∧ k≠a := by
  have n := base.apart h beam f g ne
  have x : ¬(2:ℤ)^(a+1)∣B.x (G t)-B.x (F t) := fun e => ne
    (((f.loc t).symm.trans (Int.modEq_iff_dvd.mpr e)).trans (g.loc t))
  by_contra! no
  have r : ¬(2:ℤ)^a∣B.x (G t)-B.x (F t) ∨ k=a := by
    by_cases y : (2:ℤ)^a∣B.x (G t)-B.x (F t)
    · exact Or.inr (no (((down (f.loc t) (by omega)).symm.trans
        (Int.modEq_iff_dvd.mpr y)).trans (down (g.loc t) (by omega))))
    exact Or.inl y
  obtain ⟨d,change,dx⟩ := adjust beam x r
  apply base.apart h change f g ne
  rw [show a+1+k=a+k+1 by omega] at n
  have ny := flip near n
  have eq := scale k dx
  rw [show a+k+1=a+1+k by omega] at ny
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp ny
  obtain ⟨i,hi⟩ := Int.modEq_iff_dvd.mp eq
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-j-i,?_⟩
  unfold stripe at hj ⊢
  unfold Board.x at hi
  rw [pow_add (2:ℤ) a k] at hj
  linear_combination -hj - hi

#print axioms Flat.twins
end Torus.Paired
