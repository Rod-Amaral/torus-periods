import TorusFiveDetLine

/-! A valid 125-entry table cannot contain a uniform configuration of the indicated form. -/
namespace Torus.Five.Balanced
open Torus.Pencil
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a b t : ℤ}

def Occurs (T : Data) (d : ℕ) (a b t u v : ℤ) :=
  ∃ x : I, (x.val:ℤ) ≡ t+5*u [ZMOD 125] ∧
    ((T x).val:ℤ) ≡ a+5^(d+1)*(b*v) [ZMOD 5^(3+d)]

def Uniform (T : Data) (d : ℕ) (a b t : ℤ) (F : Lift) :=
  (∀ i, Occurs T d a b t (F.x0 i) (5*F.middle i)) ∧
  (∀ i r, r=1 ∨ r= -1 → Occurs T d a b t (F.xL i r) (-1+5*F.left i)) ∧
  (∀ i r, r=1 ∨ r= -1 → Occurs T d a b t (F.xR i r) (1+5*F.right i))

theorem different {x y : I} {p q : ℤ} (hx : (x.val:ℤ) ≡ t+5*p [ZMOD 125])
    (hy : (y.val:ℤ) ≡ t+5*q [ZMOD 125]) (ne : (p:K) ≠ q) : x ≠ y := by
  rintro rfl
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp (hx.symm.trans hy)
  have e : q-p = 5*(5*r) := by omega
  have E := congrArg (Int.cast (R:=K)) e
  have five : (5:K) = 0 := by decide
  exact ne (sub_eq_zero.mp (by simpa [five] using E : (q:K)-p = 0)).symm

theorem no_uniform (ht : Valid T) (small : d ≤ 3) (bn : (b:K) ≠ 0)
    (F : Lift) (present : Uniform T d a b t F) : False := by
  obtain ⟨i,j,r,s,ij,hr,hs,col⟩ := F.obstruction
  let k := mid i j
  obtain ⟨x,hx,vx⟩ := present.1 k
  obtain ⟨y,hy,vy⟩ := present.2.1 i r hr
  obtain ⟨z,hz,vz⟩ := present.2.2 j s hs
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

#print axioms no_uniform
end Torus.Five.Balanced
