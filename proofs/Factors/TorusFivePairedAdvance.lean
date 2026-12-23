import TorusFivePairedStay

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u : ℤ} {t : ZMod p}

theorem Flat.advance (base : Flat B z t (a+k)) (h : Range a p)
    (clean : ∀ b, t∉B.bad z b) (pos : 0<k) (hi : k≤a) : Flat B z t (a+(k+1)) := by
  intro b F f r good
  have beam : Beam a k 1 := ⟨pos,hi,Or.inl (by decide)⟩
  obtain ⟨i,hi,e⟩ := base.transport h beam r (B.in_cross.mpr ⟨f.x r,f.y r⟩)
  obtain ⟨xi,yi⟩ := B.in_cross.mp hi
  obtain ⟨G,g,eq⟩ := B.column h.odd i
  rw [yi] at g
  rw [xi] at eq
  rw [←eq] at e
  have bc := base.stay h beam f g (clean b) good e
  have same := f.unique g h.odd bc
  rw [←same] at e
  unfold stripe at e
  rw [mul_one] at e
  have d := scale k ((f.loc t).trans (f.loc r).symm)
  rw [show a+(k+1)=a+1+k by omega]
  simpa only [Board.x,Board.y,sub_add_cancel] using e.add d

theorem Board.levels (B : Board a p) (h : Range a p) (z : ZMod p) :
    ∃ t, ∀ k, 0<k → k≤a+1 → Flat B z t (a+k) := by
  obtain ⟨t,clean⟩ := B.clean h z
  refine ⟨t,?_⟩
  intro k pos hi
  induction k,pos using Nat.le_induction with
  | base =>
    intro b F f r good
    obtain ⟨_,q⟩ := f.low h
    exact (q t (clean b)).symm.trans (q r good)
  | succ k lo ih =>
    exact (ih (by omega)).advance h clean lo (by omega)

#print axioms Board.levels
end Torus.Paired
