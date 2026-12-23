import TorusFiveResetSwitch

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p} {d m : ℕ}

theorem Stage.common (stage : Stage B z k) (odd : 2<p) (hi : k≤a) (f : Column B z b F)
    (r s : ZMod p) : Agree k (B.y (F r)) (B.y (F s)) := by
  obtain ⟨G,g,q⟩ := stage.sweep odd hi (f.y r) 0
  have t := (stage.test odd hi f (g.y s) (q s) (show 0≤a+1 by omega)).mp (by
    rw [Agree,pow_zero];exact Int.modEq_one)
  simpa only [Agree,Int.modEq_iff_dvd,g.x,zero_add,pow_zero,one_mul] using t

theorem Stage.share (stage : Stage B z k) (odd : 2<p) (hi : k≤a)
    (f : Column B z b F) (g : Column B z c G) (le : l≤a+1) (bc : Agree l b c) (r) :
    Agree (l+(k+1)) (B.y (F r)) (B.y (G r)) := by
  simpa only [g.x] using stage.lip odd hi f (g.y r) le (bc.trans (down (g.loc r) le).symm)

theorem Stage.present (stage : Stage B z k) (odd : 2<p) (hi : k≤a)
    (f : Column B z b F) (lo : l≤a) (em : m≤l+k) (bc : Agree l b c)
    {r s} (low : Agree m (B.y (F r)) (B.y (F s)))
    (high : ¬Agree (m+1) (B.y (F r)) (B.y (F s))) :
    ∃ G, Column B z c G := by
  have claim (j) (le : l≤j) (up : j≤a+1) :
      ∃ x E, Column B z x E ∧ Agree j x c := by
    induction j,le using Nat.le_induction with
    | base => exact ⟨b,F,f,bc⟩
    | succ j lj ih =>
      obtain ⟨x,E,e,h⟩ := ih (by omega)
      by_cases good : Agree (j+1) x c
      · exact ⟨x,E,e,good⟩
      have bx := bc.trans (down h lj).symm
      have y (t) := down (stage.share odd hi f e (by omega) bx t) (show m+1≤l+(k+1) by omega)
      obtain ⟨D,d,q⟩ := stage.switch odd hi e r (show j≤a by omega) (show m≤j+k by omega)
      have eq := q s (((down (y r) (by omega)).symm.trans low).trans (down (y s) (by omega)))
      have n : ¬Agree (j+1) x (B.x (D s)) := fun e => high
        (((y r).trans (eq.2.mp e)).trans (y s).symm)
      obtain ⟨V,v,_⟩ := d.as_column odd s
      exact ⟨_,V,v,(same_side h eq.1 n).resolve_left good⟩
  obtain ⟨x,G,g,h⟩ := claim (a+1) (by omega) le_rfl
  exact ⟨G,g.toTrack,fun r => (g.loc r).trans h⟩

#print axioms Stage.present
end Torus.Paired
