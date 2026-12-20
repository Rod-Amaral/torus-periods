import TorusFiveUniformTable

/-! Four equal 2,2,1 rows and one row containing a triple on the left.
    The extra point in that triple forces all four orientations at once. -/
namespace Torus.Five.Balanced
open Torus.Pencil
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a b t : ℤ}

def Exceptional (T : Data) (d : ℕ) (a b t : ℤ) (F : Lift) :=
  (∀ i, i ≠ 0 → Occurs T d a b t (F.x0 i) (5*F.middle i)) ∧
  (∀ i r, r=1 ∨ r= -1 ∨ (i=0 ∧ r=0) →
    Occurs T d a b t (F.xL i r) (-1+5*F.left i)) ∧
  (∀ i r, i ≠ 0 → (r=1 ∨ r= -1) →
    Occurs T d a b t (F.xR i r) (1+5*F.right i))

theorem tied : ∀ r u v : K, u ≠ 0 → v ≠ 0 → Avoids r u v →
    r+2*v ≠ 0 → r-2*v ≠ 0 → v^2=u^2 := by
  unfold Avoids
  decide +kernel

theorem residual_zero : ∀ r u v : K, u ≠ 0 → v^2=u^2 → Avoids r u v → r=0 := by
  unfold Avoids
  decide +kernel

theorem no_exception (ht : Valid T) (small : d ≤ 3) (bn : (b:K) ≠ 0)
    (F : Lift) (present : Exceptional T d a b t F) : False := by
  have nz (i j : K) (ij : i ≠ j) (jn : j ≠ 0) (kn : mid i j ≠ 0)
      (r s : ℤ) (hr : r=1 ∨ r= -1 ∨ (i=0 ∧ r=0)) (hs : s=1 ∨ s= -1) :
      F.model.R i j + (r:K)*F.radius i + 2*(s:K)*F.radius j ≠ 0 := by
    intro e
    rw [← F.residual] at e
    obtain ⟨w,hw⟩ := five_dvd _ e
    have col : (25:ℤ) ∣ F.determinant i j r s := ⟨w,by rw [F.det,hw];ring⟩
    let k := mid i j
    obtain ⟨x,hx,vx⟩ := present.1 k kn
    obtain ⟨y,hy,vy⟩ := present.2.1 i r hr
    obtain ⟨z,hz,vz⟩ := present.2.2 j s jn hs
    have d0 : (F.x0 k:K) = k := by
      have q : (5:K) = 0 := by decide
      simp [Lift.x0,q]
    have dl : (F.xL i r:K) = i := by
      have q : (5:K) = 0 := by decide
      simp [Lift.xL,Lift.x0,q]
    have dr : (F.xR j s:K) = j := by
      have q : (5:K) = 0 := by decide
      have m : (10:K) = 0 := by decide
      simp [Lift.xR,Lift.x0,q,m]
    have ki : k ≠ i := fun e => ij (by unfold k at e;linear_combination twice i j - 2*e)
    have kj : k ≠ j := fun e => ij (by unfold k at e;linear_combination 2*e - twice i j)
    have left : (F.x0 k:K) ≠ F.xL i r := by rwa [d0,dl]
    have right : (F.x0 k:K) ≠ F.xR j s := by rwa [d0,dr]
    have lr : (F.xL i r:K) ≠ F.xR j s := by rwa [dl,dr]
    have unit : (((-1+5*F.left i-5*F.middle k:ℤ):K)) ≠ 0 := by
      have q : (5:K) = 0 := by decide
      simp [q]
    apply det_line ht small (different hx hy left) (different hx hz right)
      (different hy hz lr) (u:=F.xL i r-F.x0 k) (w:=F.xR j s-F.x0 k)
      (z:=1+5*F.right j-5*F.middle k) (by rw [Int.cast_sub];exact sub_ne_zero.mpr left.symm)
      unit bn _ _ _ _ col
    · rw [mul_sub]
      simpa only [add_sub_add_left_eq_sub] using hy.sub hx
    · rw [mul_sub]
      simpa only [add_sub_add_left_eq_sub] using hz.sub hx
    · simpa only [add_sub_add_left_eq_sub,← mul_sub] using vy.sub vx
    simpa only [add_sub_add_left_eq_sub,← mul_sub] using vz.sub vx
  have avoid (i j : K) (ij : i ≠ j) (jn : j ≠ 0) (kn : mid i j ≠ 0) :
      Avoids (F.model.R i j) (F.radius i) (F.radius j) := by
    have p := nz i j ij jn kn
    refine ⟨?_,?_,?_,?_⟩
    · simpa using p 1 1 (Or.inl rfl) (Or.inl rfl)
    · simpa [sub_eq_add_neg] using p 1 (-1) (Or.inl rfl) (Or.inr rfl)
    · simpa [sub_eq_add_neg] using p (-1) 1 (Or.inr (Or.inl rfl)) (Or.inl rfl)
    simpa [sub_eq_add_neg] using p (-1) (-1) (Or.inr (Or.inl rfl)) (Or.inr rfl)
  have orient (j : K) (jn : j ≠ 0) : (F.radius j:K)^2 = (F.radius 0:K)^2 := by
    have m : mid 0 j ≠ 0 := by
      intro e
      apply jn
      have q := twice 0 j
      rw [e] at q
      simpa using q.symm
    have p := nz 0 j jn.symm jn m 0
    apply tied _ _ _ (F.nz 0) (F.nz j) (avoid 0 j jn.symm jn m)
    · simpa using p 1 (Or.inr (Or.inr ⟨rfl,rfl⟩)) (Or.inl rfl)
    simpa [sub_eq_add_neg] using p (-1) (Or.inr (Or.inr ⟨rfl,rfl⟩)) (Or.inr rfl)
  have z (i j : K) (ni : i ≠ 0) (nj : j ≠ 0) (ij : i ≠ j) (kn : mid i j ≠ 0) :
      F.model.R i j=0 :=
    residual_zero _ _ _ (F.nz i) ((orient j nj).trans (orient i ni).symm) (avoid i j ij nj kn)
  exact F.model.four_same one_ne_zero
    (z 1 2 (by decide) (by decide) (by decide) (by decide +kernel))
    (z 1 3 (by decide) (by decide) (by decide) (by decide +kernel))
    (z 2 1 (by decide) (by decide) (by decide) (by decide +kernel))
    (z 2 4 (by decide) (by decide) (by decide) (by decide +kernel))
    (z 3 1 (by decide) (by decide) (by decide) (by decide +kernel))
    (z 3 4 (by decide) (by decide) (by decide) (by decide +kernel))
    (z 4 2 (by decide) (by decide) (by decide) (by decide +kernel))
    (z 4 3 (by decide) (by decide) (by decide) (by decide +kernel))

#print axioms no_exception
end Torus.Five.Balanced
