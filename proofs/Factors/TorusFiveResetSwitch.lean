import TorusFiveResetStage

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p} {d m : ℕ}

theorem scaled_test {x y : ℤ} (e : Agree (a+1+k) (2^k*x-2^d*u) (2^k*y-2^d*v))
    (lo : l≤a+1) : Agree l x y ↔ (2:ℤ)^(l+k) ∣ 2^d*(v-u) := by
  have t := Int.modEq_iff_dvd.mp (down e (Nat.add_le_add_right lo k))
  rw [show 2^k*y-2^d*v-(2^k*x-2^d*u)=2^k*(y-x)-2^d*(v-u) by ring] at t
  have eq : Agree (l+k) (2^d*(v-u)) (2^k*(y-x)) := Int.modEq_iff_dvd.mpr t
  rw [eq.dvd_iff,Agree,Int.modEq_iff_dvd,add_comm l k,pow_add]
  exact (Int.mul_dvd_mul_iff_left (show (2:ℤ)^k≠0 by positivity)).symm

theorem Stage.test (stage : Stage B z k) (odd : 2<p) (hi : k≤a) (f : Column B z b F)
    {r} (yj : B.Y j=z) (e : Agree (a+1+k) (2^k*B.x (F r)-2^d*B.y (F r))
      (2^k*B.x j-2^d*B.y j)) (le : l≤a+1) :
    Agree l b (B.x j) ↔ (2:ℤ)^(l+k) ∣ 2^d*(B.y (F (B.X j))-B.y (F r)) := by
  constructor
  · intro h
    have low := stage.lip odd hi f yj le h
    have one := (scaled_test e le).mp ((down (f.loc r) le).trans h)
    have two := dvd_mul_of_dvd_right
      (Int.modEq_iff_dvd.mp (down low (show l+k≤l+(k+1) by omega))) ((2:ℤ)^d)
    convert dvd_sub one two using 1
    ring
  intro h
  induction l with
  | zero => rw [Agree,pow_zero];exact Int.modEq_one
  | succ l ih =>
    have prev := ih (by omega) ((pow_dvd_pow _ (show l+k≤l+1+k by omega)).trans h)
    have low := stage.lip odd hi f yj (by omega) prev
    have two := dvd_mul_of_dvd_right
      (Int.modEq_iff_dvd.mp (down low (show l+1+k≤l+(k+1) by omega))) ((2:ℤ)^d)
    refine (down (f.loc r) le).symm.trans ((scaled_test e le).mpr ?_)
    convert dvd_add h two using 1
    ring

theorem Stage.switch (stage : Stage B z k) (odd : 2<p) (hi : k≤a) (f : Column B z b F)
    (r : ZMod p) (le : l≤a) (lo : m≤l+k) :
    ∃ G, Track B z G ∧ ∀ s, Agree m (B.y (F r)) (B.y (F s)) →
      Agree l b (B.x (G s)) ∧ (Agree (l+1) b (B.x (G s)) ↔
        Agree (m+1) (B.y (F r)) (B.y (F s))) := by
  let d := l+k-m
  have ed : d+m=l+k := Nat.sub_add_cancel lo
  obtain ⟨G,g,sw⟩ := stage.sweep odd hi (f.y r) d
  refine ⟨G,g,?_⟩
  intro s h
  have e (j) (hj : j≤a+1) := stage.test odd hi f (g.y s) (sw s) hj
  rw [e _ (by omega),e _ (by omega),g.x,←ed,show l+1+k=d+(m+1) by omega,
    pow_add (2:ℤ) d m,pow_add (2:ℤ) d (m+1),Agree,Int.modEq_iff_dvd]
  exact ⟨mul_dvd_mul (dvd_refl _) (Int.modEq_iff_dvd.mp h),
    Int.mul_dvd_mul_iff_left (by positivity)⟩

#print axioms Stage.switch
end Torus.Paired
