import TorusFiveBlockWord

namespace Torus.Block
open Digits Pencil
variable {q : ℕ} [Fact q.Prime]

theorem single (odd : 2<q) : Nonempty (Seed q 1 3) := by
  have hp := Tree.prime q
  refine of_word (a:=1) (h:=2) (z:=encode q 1) (by decide) ?_ ?_ ?_
  · intro l x y d
    exact (pow_dvd_pow _ (by unfold stride;split <;> omega : l≤stride q*l)).trans (shared d)
  · intro i j d
    by_contra ne
    have neq : j.val%q ≠ i.val%q := by
      have a := i.isLt.trans_eq (pow_one q)
      have b := j.isLt.trans_eq (pow_one q)
      rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]
      exact fun he => ne (Fin.ext he.symm)
    have no := separates (a:=0) hp neq
    rw [stride,ite_eq_right odd.ne'] at no
    exact no d
  intro i j k ij ik jk L
  have no := graph hp (by decide : 0<1) i.isLt j.isLt k.isLt
    (fun e => ij (Fin.ext e)) (fun e => ik (Fin.ext e)) (fun e => jk (Fin.ext e))
  rw [cost,ite_eq_right odd.ne'] at no
  obtain ⟨x,y,u,v,hx,hy,hu,hv,eq⟩ := L
  have le : (q:ℤ)^1 ∣ (q:ℤ)^2 := pow_dvd_pow _ (by decide)
  exact no ⟨x,y,u,v,hx,hy.of_dvd le,hu,hv.of_dvd le,eq⟩

theorem double (large : 7≤q) : Nonempty (Seed q 2 5) := by
  obtain ⟨C⟩ := Cube.design large
  refine of_word (a:=2) (h:=4) (z:=Cube.pack C 2) (by decide)
    (fun d => Cube.shared C d) ?_ ?_
  · intro i j d
    by_contra ne
    have first (v : Fin (q^2)) : Cube.pack C 2 v ≡ Cube.code C v [ZMOD (q:ℤ)^4] := by
      have eq : Cube.digit q v = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
      simpa only [zero_add,eq] using Cube.first_y C 0 v
    have near := (first i).symm.trans ((Int.modEq_iff_dvd.mpr d).trans (first j))
    apply (Cube.pairs C i j ne).2
    have dv : (q:ℤ)^3*Cube.factor q i j ∣ (q:ℤ)^4 := by
      unfold Cube.factor
      split
      · rw [←pow_succ]
      rw [mul_one]
      exact pow_dvd_pow _ (by decide)
    exact dv.trans (Int.modEq_iff_dvd.mp near)
  intro i j k ij ik jk
  exact Cube.graph C large (by decide : 0<2) i.isLt j.isLt k.isLt
    (fun e => ij (Fin.ext e)) (fun e => ik (Fin.ext e)) (fun e => jk (Fin.ext e))

#print axioms single
#print axioms double
end Torus.Block
