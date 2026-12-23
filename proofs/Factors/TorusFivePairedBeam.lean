import TorusFivePairedCover

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

def Beam (a k : ℕ) (u : ℤ) := 0<k ∧ k≤a ∧ (¬2∣u ∨ k=a)

def stripe (k : ℕ) (u : ℤ) (P : Point) := P.2-2^k*u*P.1

theorem stripe_iff (P Q : Point) (u : ℤ) :
    Agree (a+1+k) (stripe k u P) (stripe k u Q) ↔
      Agree (a+1+k) (Q.2-P.2) (2^k*u*(Q.1-P.1)) := by
  simp only [Agree,stripe,Int.modEq_iff_dvd]
  rw [←dvd_neg (a:=(2:ℤ)^(a+1+k)) (b:=2^k*u*(Q.1-P.1)-(Q.2-P.2))]
  rw [show -(2^k*u*(Q.1-P.1)-(Q.2-P.2))=Q.2-2^k*u*Q.1-(P.2-2^k*u*P.1) by ring]

theorem scale (k : ℕ) {x y : ℤ} (e : Agree (a+1) x y) :
    Agree (a+1+k) (2^k*x) (2^k*y) := by
  rw [Agree,add_comm,pow_add]
  exact e.mul_left'

theorem inv_odd {u : ℤ} (unit : ¬2∣u) (a : ℕ) : ∃ t : Fin (W a),
    (¬(2:ℤ)∣t.val) ∧ Agree (a+1) 1 (u*t.val) := by
  have start : Agree 0 0 u := by rw [Agree,pow_zero];exact Int.modEq_one
  have stop : ¬Agree 1 0 u := by simpa [Agree,Int.modEq_iff_dvd] using unit
  have e : Agree 0 0 1 := by rw [Agree,pow_zero];exact Int.modEq_one
  obtain ⟨v,hv⟩ := solve_long (show 0<a+1 by omega) start stop e
  let t := Relations.red (show 0<W a by unfold W;positivity) v
  have vv : Agree (a+1) (t.val:ℤ) v := by
    simpa only [Agree,W,Nat.cast_pow,Nat.cast_ofNat] using Relations.red_eq
      (show 0<W a by unfold W;positivity) v
  have eq : Agree (a+1) 1 (u*t.val) := by
    refine Int.ModEq.trans ?_ (vv.mul_left u).symm
    rw [Int.modEq_iff_dvd]
    convert dvd_neg.mpr (Int.modEq_iff_dvd.mp hv) using 1
    ring
  refine ⟨t,?_,eq⟩
  intro d
  have q := (down eq (show 1≤a+1 by omega)).dvd_iff.mpr (by simpa using dvd_mul_of_dvd_right d u)
  norm_num at q

theorem ray_odd {u t : ℤ} (hi : k≤a) (inv : Agree (a+1) 1 (u*t)) (P Q : Point) :
    OnRay (W a) (H a) P Q (t,2^k) ↔ Agree (a+1+k) (stripe k u P) (stripe k u Q) := by
  rw [stripe_iff]
  simp only [OnRay,H,W,Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · rintro ⟨v,x,y⟩
    have e : Agree (a+1) v (u*(Q.1-P.1)) := by
      refine Int.ModEq.trans ?_ (x.mul_left u).symm
      simpa only [mul_one,mul_left_comm v u] using inv.mul_left v
    rw [mul_assoc]
    exact (down y (by omega)).trans (by rw [mul_comm v];exact scale k e)
  intro h
  have div : (2:ℤ)^k ∣ Q.2-P.2 :=
    (down h (show k≤a+1+k by omega)).dvd_iff.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨v,hv⟩ := div
  rw [hv,mul_assoc,Agree,add_comm (a+1),pow_add] at h
  have e : Agree (a+1) v (u*(Q.1-P.1)) := Int.ModEq.mul_left_cancel' (by positivity) h
  refine ⟨v,?_,by rw [hv,mul_comm]⟩
  refine Int.ModEq.trans ?_ (e.mul_right t).symm
  simpa only [mul_one,mul_comm u (Q.1-P.1),mul_assoc] using inv.mul_left (Q.1-P.1)

#print axioms ray_odd
end Torus.Paired
