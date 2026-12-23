import TorusFivePairedColumn

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

theorem transfer_bit {u v x y : ℤ} (_le : l≤k) (hi : k≤a) (d : ℕ) (ed : d+l=k)
    (e : Agree (a+1) (x-2^d*u) (y-2^d*v)) :
    Agree (k+1) x y ↔ Agree (l+1) u v := by
  have ec := Int.modEq_iff_dvd.mp (down e (show k+1≤a+1 by omega))
  have red : (2:ℤ)^(k+1) ∣ 2^d*(v-u) ↔ (2:ℤ)^(l+1) ∣ v-u := by
    conv => lhs;lhs;rw [←ed,add_assoc,pow_add]
    exact Int.mul_dvd_mul_iff_left (by positivity)
  rw [Agree,Agree,Int.modEq_iff_dvd,Int.modEq_iff_dvd,←red]
  constructor
  · intro h
    convert dvd_sub h ec using 1
    ring
  intro h
  convert dvd_add ec h using 1
  ring

theorem Column.switch (f : Column B z b F) (odd : 2<p) (le : l≤k) (hi : k≤a)
    (r : ZMod p) :
    ∃ G, Track B z G ∧ ∀ s, Agree l (B.y (F r)) (B.y (F s)) →
      Agree k b (B.x (G s)) ∧ (Agree (k+1) b (B.x (G s)) ↔
        Agree (l+1) (B.y (F r)) (B.y (F s))) := by
  let d := k-l
  have ed : d+l=k := Nat.sub_add_cancel le
  obtain ⟨G,g,on,_⟩ := B.track odd (2^d) (F r)
  rw [f.y] at g
  refine ⟨G,g,?_⟩
  intro s h
  have e := (B.col_eq (2^d) _ _).mp ((B.vertical (2^d) _ _).mp (on s)).symm
  have step (n) (hn : n≤l) : Agree n (B.x (F r)) (B.x (G s)) := by
    induction n with
    | zero => rw [Agree,pow_zero];exact Int.modEq_one
    | succ n ih =>
      have x := ((down (f.loc s) (show n≤a+1 by omega)).trans (down (f.loc r) (by omega)).symm).trans
        (ih (by omega))
      have y := B.lip odd ((f.x s).trans (g.x s).symm) ((f.y s).trans (g.y s).symm)
        (by omega) x
      exact lift_agree e (by omega) (dvd_mul_of_dvd_right
        (Int.modEq_iff_dvd.mp ((down h hn).trans y)) _)
  have x := ((down (f.loc s) (show l≤a+1 by omega)).trans (down (f.loc r) (by omega)).symm).trans
    (step l le_rfl)
  have y := B.lip odd ((f.x s).trans (g.x s).symm) ((f.y s).trans (g.y s).symm)
    (by omega) x
  have div : (2:ℤ)^k ∣ 2^d*(B.y (G s)-B.y (F r)) := by
    rw [←ed,pow_add]
    exact mul_dvd_mul (dvd_refl _) (Int.modEq_iff_dvd.mp (h.trans (down y (by omega))))
  refine ⟨(down (f.loc r) (by omega)).symm.trans (lift_agree e (by omega) div),?_⟩
  have ie := transfer_bit le hi d ed e
  have bx := down (f.loc r) (show k+1≤a+1 by omega)
  exact ⟨fun q => (ie.mp (bx.trans q)).trans y.symm,fun q => bx.symm.trans (ie.mpr (q.trans y))⟩

#print axioms Column.switch
end Torus.Paired
