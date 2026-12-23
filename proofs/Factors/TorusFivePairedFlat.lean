import TorusFivePairedBad

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

def Flat (B : Board a p) (z t : ZMod p) (n : ℕ) :=
  ∀ ⦃b F⦄, Column B z b F → ∀ r, r∉B.bad z b → Agree n (B.y (F t)) (B.y (F r))

theorem Column.low (f : Column B z b F) (h : Range a p) :
    ∃ t, ∀ r, r∉B.bad z b → Agree (a+1) (B.y (F t)) (B.y (F r)) := by
  obtain ⟨u,U,size,same⟩ := f.nearly h.odd h.wide le_rfl
  have large : 2<U.card := by have := h.repeats;omega
  obtain ⟨t,ht⟩ := card_pos.mp (lt_trans (by decide) large)
  refine ⟨t,?_⟩
  intro r good
  suffices claim : ∀ l≤a+1, Agree l (B.y (F t)) (B.y (F r)) from claim _ le_rfl
  intro l hi
  induction l with
  | zero => rw [Agree,pow_zero];exact Int.modEq_one
  | succ l ih =>
    obtain ⟨G,g,sw⟩ := f.switch h.odd (show l≤a by omega) le_rfl t
    have eq := f.toTrack.interp g h.odd large (by
      intro i hi
      have e := (same t ht).symm.trans (same i hi)
      obtain ⟨Q,q,qi⟩ := g.as_column h.odd i
      have x := (sw i (down e (by omega))).2.mpr (down e (by omega))
      rw [f.unique q h.odd x,qi])
    have step := sw r (ih (by omega))
    apply step.2.mp
    by_contra n
    obtain ⟨Q,q,qr⟩ := g.as_column h.odd r
    exact good (f.bad q step.1 n (by rw [qr,eq]))

theorem Board.flat_base (B : Board a p) (h : Range a p) (z : ZMod p) :
    ∃ t, Flat B z t (a+1) := by
  obtain ⟨t,good⟩ := B.clean h z
  refine ⟨t,?_⟩
  intro b F f r e
  obtain ⟨u,hg⟩ := f.low h
  exact (hg t (good b)).symm.trans (hg r e)

#print axioms Board.flat_base
end Torus.Paired
