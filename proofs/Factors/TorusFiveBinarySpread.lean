import TorusFiveBinaryGrid

/-! A constant ternary digit in one section forces it throughout that parity. -/
namespace Torus.BinaryThree
open BinaryCases.Six
variable {n : ℕ} (B : Board n)

def Board.mono (r : K) (s : Par) (z : K) :=
  ∀ i, B.r i=r → B.par i=s → B.z i=z

theorem Board.pick (r : K) : ∃ s z, B.mono r s z := by
  obtain ⟨g,_,rr,_,ep,_,_⟩ := B.grid r
  let i := g (0,0)
  let j := g (0,1)
  have ri : B.r i=r := rr _
  have pi : B.par i=0 := ep _
  have rj : B.r j=r := rr _
  have pj : B.par j=1 := ep _
  by_cases a : B.mono r 0 (B.z i)
  · exact ⟨0,B.z i,a⟩
  unfold Board.mono at a
  push Not at a
  obtain ⟨k,rk,pk,ne⟩ := a
  have few : ∀ a b c d : K, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c=d := by decide
  refine ⟨1,B.z j,?_⟩
  intro l rl pl
  exact few _ _ _ _ ne
    (B.cross (rk.trans rl.symm) (by rw [pk,pl];decide))
    (B.cross (rk.trans rj.symm) (by rw [pk,pj];decide))
    (B.cross (ri.trans rl.symm) (by rw [pi,pl];decide))
    (B.cross (ri.trans rj.symm) (by rw [pi,pj];decide))

theorem Board.spread {r : K} {s : Par} {z : K} (h : B.mono r s z) :
    ∀ i, B.par i=s → B.z i=z := by
  intro i hi
  by_cases e : B.r i=r
  · exact h i e hi
  obtain ⟨g,inj,rr,c⟩ := B.slice r
  obtain ⟨j,k,jk,pj,pk,line⟩ := Shear.hit_target c (B.f i)
  have nj (u) : g u≠i := fun he => e ((congrArg B.r he.symm).trans (rr u))
  have a := h (g j) (rr j) (Eq.trans pj hi)
  have b := h (g k) (rr k) (Eq.trans pk hi)
  by_contra ng
  exact B.avoid (inj.ne jk) (nj _) (nj _) line
    (mixed (Prod.ext ((rr j).trans (rr k).symm) (a.trans b.symm)) (fun he => ng (he.trans a)))

theorem Board.common : ∃ s z, ∀ i, B.par i=s → B.z i=z := by
  obtain ⟨s,z,h⟩ := B.pick 0
  exact ⟨s,z,B.spread h⟩

theorem Board.separate {i j k : I n} (ij : i≠j) (r : B.r i=B.r j) (ne : B.r i≠B.r k)
    (z : B.z i=B.z j) (line : Line (M n) (N n) (B.f i) (B.f j) (B.f k)) :
    B.high i ≠ B.high j := by
  intro eq
  apply B.avoid ij (fun h => ne (congrArg B.r h)) (fun h => ne (r.trans (congrArg B.r h))) line
  by_cases e : B.z k=B.z i
  · apply restore z.symm e
    rw [plane_det (by decide : Nat.Prime 3)]
    have he : xy 3 (shrink (B.f i))=xy 3 (shrink (B.f j)) := Prod.ext r eq
    rw [he]
    simp [det]
  exact mixed (Prod.ext r z) e

#print axioms Board.common
end Torus.BinaryThree
