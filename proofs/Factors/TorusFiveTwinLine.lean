import TorusFiveTwinParams
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
open Torus.Mirror
variable {T : Twin q p f} (F : Frame T)

def Frame.atRow (w : P) := F.a+(F.b-F.a)*w
def Frame.label (μ : P) (x : Q) : P := μ/F.c x

omit [Fact q.Prime] in
theorem Frame.row_inj : Function.Injective F.atRow := by
  intro i j e
  exact mul_left_cancel₀ (sub_ne_zero.mpr F.ne.symm) (add_left_cancel e)

omit [Fact q.Prime] in
theorem Frame.valid {w : P} (ok : good w) : F.atRow w∈T.S.main := by
  rw [F.inside,←show F.atRow 0=F.a by simp [Frame.atRow],
    ←show F.atRow 1=F.b by simp [Frame.atRow]]
  exact ⟨F.row_inj.ne ok.1,F.row_inj.ne ok.2⟩

omit [Fact q.Prime] in
theorem Frame.label_ok {μ : P} (nz : μ≠0) (skip : ∀ x, F.c x≠μ) (x:Q) :
    good (F.label μ x) :=
  ⟨div_ne_zero nz (F.nz x),fun h => skip x ((div_eq_one_iff_eq (F.nz x)).mp h).symm⟩

omit [Fact q.Prime] in
theorem Frame.straight (μ t : P) (b : Bool) :
    ∃ m n : P, ∀ x:Q,
      let r := F.atRow (mirror b (t*F.label μ x))
      T.Z x r=m*r+n := by
  let d := F.b-F.a
  have e (x) : F.label μ x*F.c x=μ := div_mul_cancel₀ _ (F.nz x)
  cases b
  · refine ⟨F.m+μ*d*t,F.n-μ*d*t*F.b,?_⟩
    intro x
    let r := F.atRow (mirror false (t*F.label μ x))
    have g : F.c x*(r-F.a)=μ*d*t := by
      simp only [r,Frame.atRow,mirror,Bool.false_eq_true,↓reduceIte,d]
      linear_combination (F.b-F.a)*t*e x
    change T.Z x r= _
    rw [F.eq]
    linear_combination (r-F.b)*g
  refine ⟨F.m-μ*d*t,F.n+μ*d*t*F.a,?_⟩
  intro x
  let r := F.atRow (mirror true (t*F.label μ x))
  have g : F.c x*(r-F.b)= -(μ*d*t) := by
    simp only [r,Frame.atRow,mirror,↓reduceIte,d]
    linear_combination -(F.b-F.a)*t*e x
  change T.Z x r= _
  rw [F.eq]
  linear_combination (r-F.a)*g

#print axioms Frame.straight
end Torus.Strips
