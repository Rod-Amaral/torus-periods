import TorusFiveGrid

/-! No grid with the determinant property can contain the uniform pattern. -/
namespace Torus.Five.Profile
open Torus.Five.Balanced
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {M : Grid} {f : K → Row}

def Straight (M : Grid) (F : Lift) :=
  (∀ i, M (F.x0 i) (5*F.middle i)) ∧
  (∀ i r, r=1 ∨ r= -1 → M (F.xL i r) (-1+5*F.left i)) ∧
  (∀ i r, r=1 ∨ r= -1 → M (F.xR i r) (1+5*F.right i))

theorem Safe.no_straight (h : Safe M) (F : Lift) (present : Straight M F) : False := by
  obtain ⟨i,j,r,s,ij,hr,hs,col⟩ := F.obstruction
  let k := mid i j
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
  exact h.det (present.1 k) (present.2.1 i r hr) (present.2.2 j s hs) left right lr unit col

namespace Form
variable (G : Form)
def InGrid (M : Grid) (f : K → Row) :=
  ∀ i h, tag h → (G.Y i h:K) = center (f i) + h*radius (f i) ∧
    ∀ r : ℤ, r = 1 ∨ r = -1 →
      M (rep i + 5*(G.X i + r*arm h*G.R i)) (G.Y i h)

theorem straight (pr : G.InGrid M f)
    (base : ∀ i, radius (f i) = 1 ∧ center (f i) = 0) : Straight M G.flat := by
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

#print axioms straight
end Form
end Torus.Five.Profile
