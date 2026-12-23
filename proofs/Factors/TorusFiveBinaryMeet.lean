import TorusFiveBinaryTight

/-! Any target with more matching vertical digits than horizontal ones
lies on a secant through the specified point. -/
namespace Torus.Shear
open Finset
open scoped Classical
variable {a j : ℕ} {g : Ix 2 (a+1) → Point}

theorem secant (c : First g) (u : Ix 2 (a+1)) (P : Point)
    (hj : j<a+1) (near : close 2 j (P.1-(g u).1) (P.2-(g u).2)) :
    ∃ v, u≠v ∧ (2:ℤ) ∣ (g v).2-(g u).2 ∧
      Line (2^(a+1)) (2^(a+1+a)) (g u) (g v) P := by
  let z : Ix 2 (a+1) := ⟨0,by positivity⟩
  let one : Ix 2 (a+1) := ⟨1,by have := Nat.two_pow_pos (a+1);omega⟩
  obtain ⟨i,ui⟩ : ∃ i : Ix 2 (a+1), u≠i := by
    by_cases h : u=z
    · exact ⟨one,by rw [h];intro e;exact (by decide : (0:ℕ)≠1) (congrArg Fin.val e)⟩
    exact ⟨z,h⟩
  let f (v : Ix 2 (a+1)) := if v=i then P else g v
  have iu : f u = g u := ite_eq_right ui
  have ii : f i = P := ite_eq_left rfl
  have mem : i ∈ selected 2 (a+1) j f u := mem_filter.mpr ⟨mem_univ _, by rwa [ii,iu]⟩
  have lo := degree_ge Nat.prime_two hj a mem
  by_contra ng
  have vanish (d : Point) (h : countRay g u d=1) (even : (2:ℤ) ∣ d.2) : mark f u i a d=0 := by
    unfold mark
    apply ite_eq_right
    rintro ⟨_,q,qx,qy⟩
    rw [ii,iu] at qx qy
    unfold countRay mark at h
    rw [← card_filter] at h
    obtain ⟨v,hv⟩ := card_pos.mp (h.symm ▸ (by decide : 0 < (1:ℕ)))
    obtain ⟨uv,t,tx,ty⟩ := (mem_filter.mp hv).2
    have d2 : (2:ℤ) ∣ (↑(2^(a+1+a):ℕ):ℤ) := by
      rw [Nat.cast_pow,Nat.cast_ofNat];exact dvd_pow_self _ (by omega)
    have twice := (ty.of_dvd d2).dvd_iff.mpr (dvd_mul_of_dvd_right even _)
    exact ng ⟨v,uv,twice,t,q,d.1,d.2,tx,ty,qx,qy⟩
  have eq : degree f u i a=0 := by
    unfold degree
    apply Nat.add_eq_zero_iff.mpr
    constructor
    · refine sum_eq_zero fun l hl => sum_eq_zero fun t ht => ?_
      apply vanish _ ((tight c u).1 l hl t ht)
      exact dvd_pow_self _ (Nat.succ_ne_zero _)
    refine sum_eq_zero fun t ht => ?_
    apply vanish _ ((tight c u).2 t ht)
    exact dvd_mul_of_dvd_right (mem_filter.mp ht).2 _
  rw [eq] at lo
  exact (not_le_of_gt (Nat.two_pow_pos j)) lo

theorem across (c : First g) (u : Ix 2 (a+1)) (P : Point)
    (x : ¬(2:ℤ) ∣ P.1-(g u).1) (y : (2:ℤ) ∣ P.2-(g u).2) :
    ∃ v, u≠v ∧ (2:ℤ) ∣ (g v).2-(g u).2 ∧
      Line (2^(a+1)) (2^(a+1+a)) (g u) (g v) P :=
  secant c u P (j:=0) (by omega) ⟨by simp,by simpa using x,by simpa using y⟩

#print axioms secant
end Torus.Shear
