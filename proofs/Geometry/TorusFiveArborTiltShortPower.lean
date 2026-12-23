import TorusFiveArborTiltAvoid
import TorusFiveHeights
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

open Torus.Pencil Torus.Tree Torus.Square
variable [Fintype ι] [Fact p.Prime] {g:ℤ→ι}

theorem Layer.feasible (ha:0<a) (H:Layer p a f univ g) (cap:Cap (p^a) (p^b) f):
    ∃ z, Feasible p a b z:=by
  let G:ℕ→ι:=fun x=>g x
  have ex (x:ℕ):(x:ℤ) ≡ (f (G x)).1 [ZMOD (p^a:ℕ)]:=by
    rw [Nat.cast_pow]
    exact (H.col x).symm
  have inj (x y : ℕ) (hx : x < p^a) (hy : y < p^a) (ne : x ≠ y) : G x ≠ G y := by
    intro e
    have q := ex x
    rw [e] at q
    exact ne ((Int.natCast_modEq_iff.mp (q.trans (ex y).symm)).eq_of_lt_of_lt hx hy)
  have d (x : ℕ) : (p:ℤ) ∣ (f (G x)).2 - (f (G 0)).2 := by
    simpa [G] using Int.modEq_iff_dvd.mp (H.strict 0 ha 0 x (by simp [Int.modEq_iff_dvd]))
  choose v hv using d
  let z (x : ℕ) := v (x%p^a)
  refine ⟨z,?_,?_⟩
  · intro j x y h
    by_cases le : a ≤ j
    · have eq : x%p^a = y%p^a := Digits.mod_nat.mp ((pow_dvd_pow _ le).trans h)
      simp [z,eq]
    have hj : j < a := by omega
    have h' : (p:ℤ)^j ∣ (↑(y%p^a):ℤ)-↑(x%p^a) := by
      rw [Digits.mod_nat]
      unfold Nat.ModEq
      rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj.le),Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj.le)]
      exact Digits.mod_nat.mp h
    apply Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)
    unfold z
    rw [← pow_succ',mul_sub,← hv,← hv,sub_sub_sub_cancel_right]
    exact Int.modEq_iff_dvd.mp (H.strict j hj _ _ (Int.modEq_iff_dvd.mpr h'))
  · intro i hi j hj l hl ij il jl
    rintro ⟨r,s,t,u,rx,ry,sx,sy⟩
    simp only [pt,z,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hl,
      ← hv,sub_sub_sub_cancel_right] at ry sy
    exact cap _ _ _ (inj _ _ hi hj ij) (inj _ _ hi hl il) (inj _ _ hj hl jl)
      ⟨r,s,t,u,((ex j).sub (ex i)).symm.trans rx,ry,((ex l).sub (ex i)).symm.trans sx,sy⟩


/-- If only one point is missing at a prime power, a full layer
    already exists. The new full configuration may use different points. -/
theorem shortPower (ha:0<a) (ab:a≤b) (cap:Cap (p^a) (p^b) f)
    (size:Fintype.card ι+1=2*p^a):tau (p^a) (p^b)=2*p^a:=by
  let _:NeZero (p^a):=⟨pow_ne_zero _ (prime p).ne_zero⟩
  obtain ⟨g,G⟩:=shortLayer (prime p) (le_refl 2) (size.trans (mul_comm _ _)) (capBound cap)
  obtain ⟨z,Z⟩:=G.feasible ha cap
  exact double_feasible ha ab Z

#print axioms shortPower

end Torus.Projection
