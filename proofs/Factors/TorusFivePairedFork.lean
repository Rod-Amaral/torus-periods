import TorusFivePairedSwitch

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

theorem same_side {x y w : ℤ} (hy : Agree k x y) (hw : Agree k x w)
    (n : ¬Agree (k+1) x w) : Agree (k+1) x y ∨ Agree (k+1) w y := by
  by_cases e : Agree (k+1) x y
  · exact Or.inl e
  exact Or.inr ((flip hw n).trans (flip hy e).symm)

structure Fork (B : Board a p) (z : ZMod p) (b : ℤ) (l : ℕ) (u : ℤ)
    (S T : Finset (ZMod p)) : Prop where
  low : l≤a
  root : ∃ F, Column B z b F ∧ (∀ r∈S, Agree (l+1) u (B.y (F r))) ∧
    (∀ r∈T, Agree l u (B.y (F r)) ∧ ¬Agree (l+1) u (B.y (F r)))
  left : 2<S.card
  right : 2<T.card

variable {u : ℤ} {S T : Finset (ZMod p)}

theorem Fork.step (d : Fork B z b l u S T) {x : ℤ} (hx : Agree l b x)
    (f : Column B z x F) (odd : 2<p) (le : l≤k) (hi : k≤a) :
    ∃ G, Track B z G ∧ (∀ r∈S, Agree (k+1) x (B.x (G r))) ∧
      (∀ r∈T, Agree k x (B.x (G r)) ∧ ¬Agree (k+1) x (B.x (G r))) := by
  obtain ⟨E,e,es,et⟩ := d.root
  have ly := e.lip f odd d.low hx
  obtain ⟨s,hs⟩ := card_pos.mp (lt_trans (by decide) d.left)
  obtain ⟨G,g,sw⟩ := f.switch odd le hi s
  have v := (es s hs).trans (ly s)
  refine ⟨G,g,?_,?_⟩
  · intro r hr
    have eq := v.symm.trans ((es r hr).trans (ly r))
    exact (sw r (down eq (by omega))).2.mpr eq
  intro r hr
  have q := (et r hr).1.trans (down (ly r) (by omega))
  have pair := sw r ((down v (by omega)).symm.trans q)
  exact ⟨pair.1,fun h => (et r hr).2 ((v.trans (pair.2.mp h)).trans (ly r).symm)⟩

theorem Fork.present (d : Fork B z b l u S T) (odd : 2<p) (bc : Agree l b c) :
    ∃ F, Column B z c F := by
  have claim (j) (lo : l≤j) (hi : j≤a+1) :
      ∃ x F, Column B z x F ∧ Agree j x c := by
    induction j,lo using Nat.le_induction with
    | base =>
      obtain ⟨E,e,_⟩ := d.root
      exact ⟨b,E,e,bc⟩
    | succ k le ih =>
      obtain ⟨x,F,f,h⟩ := ih (by omega)
      by_cases good : Agree (k+1) x c
      · exact ⟨x,F,f,good⟩
      have bx := bc.trans (down h le).symm
      obtain ⟨G,g,_,t⟩ := d.step bx f odd le (by omega)
      obtain ⟨r,hr⟩ := card_pos.mp (lt_trans (by decide) d.right)
      obtain ⟨E,e,_⟩ := g.as_column odd r
      exact ⟨_,E,e,(same_side h (t r hr).1 (t r hr).2).resolve_left good⟩
  obtain ⟨x,F,f,h⟩ := claim (a+1) (by have := d.low;omega) le_rfl
  exact ⟨F,f.toTrack,fun r => (f.loc r).trans h⟩

#print axioms Fork.present
end Torus.Paired
