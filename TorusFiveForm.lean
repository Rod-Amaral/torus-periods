import TorusFiveShape
import TorusFiveSeven

/-! A coordinate representation of five lifted 2,2,1 rows. -/
namespace Torus.Five.Profile
open Torus.Pencil Balanced
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a b t : ℤ} {f : K → Row}

structure Form where
  X : K → ℤ
  R : K → ℤ
  Y : K → ℤ → ℤ
  unit : ∀ i, (R i:K) ≠ 0

def arm (h : ℤ) := if h=0 then (0:ℤ) else if h= -1 then 1 else 2
def tag (h : ℤ) := h = 0 ∨ h = -1 ∨ h = 1

namespace Form
variable (G : Form)

def Placed (T : Data) (d : ℕ) (a b t : ℤ) (f : K → Row) :=
  ∀ i h, tag h → (G.Y i h:K) = center (f i) + h*radius (f i) ∧
    ∀ r : ℤ, r = 1 ∨ r = -1 →
      Occurs T d a b t (rep i + 5*(G.X i + r*arm h*G.R i)) (G.Y i h)

def flat : Lift where
  center := G.X
  radius := G.R
  left i := (G.Y i (-1)+1)/5
  middle i := G.Y i 0/5
  right i := (G.Y i 1-1)/5
  nz := G.unit

theorem uniform (pr : G.Placed T d a b t f)
    (base : ∀ i, radius (f i) = 1 ∧ center (f i) = 0) : Uniform T d a b t G.flat := by
  have eq (i h) (e : tag h) : 5 ∣ G.Y i h - h := by
    apply five_dvd
    rw [Int.cast_sub,(pr i h e).1,(base i).1,(base i).2]
    ring
  refine ⟨?_,?_,?_⟩
  · intro i
    have q := (pr i 0 (Or.inl rfl)).2 1 (Or.inl rfl)
    have m : (5:ℤ) ∣ G.Y i 0 := by simpa using eq i 0 (Or.inl rfl)
    simpa [flat,Lift.x0,arm,Int.mul_ediv_cancel' m] using q
  · intro i r hr
    have q := (pr i (-1) (Or.inr (Or.inl rfl))).2 r hr
    have m : (5:ℤ) ∣ G.Y i (-1)+1 := by simpa using eq i (-1) (Or.inr (Or.inl rfl))
    have v : -1+5*G.flat.left i = G.Y i (-1) := by
      unfold flat
      dsimp only
      rw [Int.mul_ediv_cancel' m]
      ring
    rw [v,show G.flat.xL i r = rep i + 5*(G.X i+r*arm (-1)*G.R i) by
      simp [flat,Lift.xL,Lift.x0,arm]
      ring]
    exact q
  intro i r hr
  have q := (pr i 1 (Or.inr (Or.inr rfl))).2 r hr
  have v : 1+5*G.flat.right i = G.Y i 1 := by
    unfold flat
    dsimp only
    rw [Int.mul_ediv_cancel' (eq i 1 (Or.inr (Or.inr rfl)))]
    ring
  rw [v,show G.flat.xR i r = rep i + 5*(G.X i+r*arm 1*G.R i) by
    simp [flat,Lift.xR,Lift.x0,arm]
    ring]
  exact q

def next (Y C A v : ℤ) := rep ((((Y-C-A*v)/5 : ℤ):K) / A)

theorem resize {Y C A v : ℤ} (unit : (A:K) ≠ 0) (e : (Y:K) = C+A*v) :
    Y ≡ C + A*(v+5*next Y C A v) [ZMOD 25] := by
  let w := (Y-C-A*v)/5
  have h : (5:ℤ) ∣ Y-C-A*v := five_dvd _ (by push_cast;linear_combination e)
  have he : 5*w = Y-C-A*v := Int.mul_ediv_cancel' h
  have z : (5:ℤ) ∣ A*next Y C A v-w := by
    apply five_dvd
    rw [Int.cast_sub,Int.cast_mul,next,cast_rep,mul_div_cancel₀ _ unit]
    exact sub_self _
  obtain ⟨k,hk⟩ := z
  apply Int.modEq_iff_dvd.mpr
  refine ⟨k,?_⟩
  linear_combination 5*hk+he

#print axioms uniform
#print axioms resize
end Form
end Torus.Five.Profile
