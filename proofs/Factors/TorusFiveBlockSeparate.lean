import TorusFivePowerStep
import TorusLinearPrime

/-! Composition of a full first block and an arbitrary compatible last block. -/
namespace Torus.Block
open Digits Pencil
variable {q a b c k h : ℕ} [Fact q.Prime] {z : ℕ → ℤ}

def word (q k : ℕ) (z : ℕ → ℤ) (i x : ℕ) : Point :=
  (x, i+(q:ℤ)^k*z x)

def tile (q b c k : ℕ) (z : ℕ → ℤ) (P : Point) (i x : ℕ) : Point :=
  (P.1+(q:ℤ)^b*x,P.2+(q:ℤ)^c*(word q k z i x).2)

theorem one_block (hz : Feasible q a (h+1) z) (ab : a≤h+1)
    {i j : ℕ} (hi : i<q^k) (hj : j<q^k)
    (x y w : Fin (q^a)) (xy : x≠y) (xw : i=j → x≠w) (yw : i=j → y≠w) :
    ¬Flat ((q:ℤ)^a) ((q:ℤ)^(k+h))
       (word q k z i x) (word q k z i y) (word q k z j w) := by
  have hp := Tree.prime q
  have nz : (q:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  by_cases same : i=j
  · subst j
    intro L
    rw [pow_add,←one_mul ((q:ℤ)^a)] at L
    apply hz.plain x.isLt y.isLt w.isLt (fun e => xy (Fin.ext e))
      (fun e => xw rfl (Fin.ext e)) (fun e => yw rfl (Fin.ext e))
    apply shrink one_ne_zero (pow_ne_zero _ nz) L <;> simp [word,pair,mul_sub]
  apply exclude (s:=0) (T:=k) hp (by omega) (by omega)
  · simp
  · intro d
    exact xy (Fin.ext ((mod_nat.mp d).eq_of_lt_of_lt x.isLt y.isLt))
  · intro d
    have e : (q:ℤ)^k ∣ (j:ℤ)-i := by
      convert dvd_sub d (dvd_mul_right ((q:ℤ)^k) (z w-z x)) using 1
      unfold word
      dsimp
      ring
    exact same ((mod_nat.mp e).eq_of_lt_of_lt hi hj)
  intro l _ hl d
  refine ⟨by omega,?_⟩
  simp only [word,add_sub_add_left_eq_sub,←mul_sub,add_comm l k,pow_add]
  exact mul_dvd_mul_left _ (hz.lip d)

theorem apart (hz : Feasible q a (h+1) z) (ab : a≤h+1) (enough : b≤k)
    {P R : Point} (ne : ¬ (q:ℤ)^c ∣ R.2-P.2)
    (i j : ℕ) (x y w : Fin (q^a)) (xy : x≠y) :
    ¬Flat ((q:ℤ)^(b+a)) ((q:ℤ)^(c+(k+h)))
       (tile q b c k z P i x) (tile q b c k z P i y) (tile q b c k z R j w) := by
  have hp := Tree.prime q
  have nz : (q:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have dx : (tile q b c k z P i y).1-(tile q b c k z P i x).1 = (q:ℤ)^b*((y.val:ℤ)-x.val) :=
    by simp [tile,mul_sub]
  apply exclude (s:=b) (T:=c) hp (by omega) (by omega)
  · rw [dx];exact dvd_mul_right _ _
  · rw [dx,pow_add,Int.mul_dvd_mul_iff_left (pow_ne_zero b nz)]
    exact fun e => xy (Fin.ext ((mod_nat.mp e).eq_of_lt_of_lt x.isLt y.isLt))
  · intro e
    apply ne
    convert dvd_sub e (dvd_mul_right ((q:ℤ)^c) ((word q k z j w).2-(word q k z i x).2)) using 1
    simp only [tile]
    ring
  intro l bl la d
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le bl
  rw [dx,pow_add,Int.mul_dvd_mul_iff_left (pow_ne_zero b nz)] at d
  refine ⟨by omega,?_⟩
  simp only [tile,word,add_sub_add_left_eq_sub,←mul_sub]
  have e : (q:ℤ)^(c+(k+r)) ∣ (q:ℤ)^c*((q:ℤ)^k*(z y-z x)) := by
    rw [pow_add,pow_add]
    exact mul_dvd_mul_left _ (mul_dvd_mul_left _ (hz.lip d))
  exact (pow_dvd_pow _ (by omega : b+r+c≤c+(k+r))).trans e

#print axioms one_block
#print axioms apart
end Torus.Block
