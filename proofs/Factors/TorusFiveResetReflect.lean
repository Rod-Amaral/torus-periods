import TorusFiveResetPresent

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p} {d m : ℕ}

theorem Stage.reflect (stage : Stage B z k) (odd : 2<p) (hi : k≤a) (f : Column B z b F)
    (r : ZMod p) (le : l≤a) (lo : m≤l+k) :
    ∃ G, Track B z G ∧ G r=F r ∧ ∀ s, Agree m (B.y (F r)) (B.y (F s)) →
      Agree l b (B.x (G s)) ∧ (Agree (l+1) b (B.x (G s)) ↔
        Agree (m+1) (B.y (F r)) (B.y (F s))) := by
  let d := l+k-m
  have ed : d+m=l+k := Nat.sub_add_cancel lo
  obtain ⟨G,g,sw⟩ := stage.sweep odd hi (f.y r) d
  refine ⟨G,g,?_,?_⟩
  · have eq := (stage.test odd hi f (g.y r) (sw r) le_rfl).mpr (by rw [g.x,sub_self,mul_zero];exact dvd_zero _)
    obtain ⟨E,e,er⟩ := g.as_column odd r
    rw [f.unique e odd eq,er]
  intro s h
  have e (j) (hj : j≤a+1) := stage.test odd hi f (g.y s) (sw s) hj
  rw [e l (by omega),e (l+1) (by omega),g.x,←ed,show l+1+k=d+(m+1) by omega,
    pow_add (2:ℤ) d m,pow_add (2:ℤ) d (m+1),Agree,Int.modEq_iff_dvd]
  exact ⟨mul_dvd_mul (dvd_refl _) (Int.modEq_iff_dvd.mp h),
    Int.mul_dvd_mul_iff_left (by positivity)⟩

theorem Cluster.reflect (d : Cluster B z b F (l+1)) (stage : Stage B z k)
    (odd : 2<p) (hi : k≤a) (bc : Agree l b c) (nc : ¬Agree (l+1) b c)
    (em : m≤l+k) (many : 2<R.card)
    (sel : DigitGroup (B.y ∘ F) (m+1) u R) {t} (out : ¬Agree (m+1) u (B.y (F t))) :
    ∃ G, Column B z c G ∧ B.high (F t)=B.high (G t) := by
  obtain ⟨j,hj,h,n⟩ := first_diff out
  have le : l≤a := by have := d.le;omega
  have y (s) (hs : s∈R) : Agree j (B.y (F t)) (B.y (F s)) ∧
      ¬Agree (j+1) (B.y (F t)) (B.y (F s)) := by
    have low := down (sel s hs) (show j+1≤m+1 by omega)
    exact ⟨h.symm.trans (down low (by omega)),fun e => n (low.trans e.symm)⟩
  obtain ⟨s,hs⟩ := card_pos.mp (lt_trans (by decide) many)
  obtain ⟨G,g⟩ := stage.present odd hi d.toColumn le (show j≤l+k by omega) bc (y s hs).1 (y s hs).2
  obtain ⟨E,e,et,sw⟩ := stage.reflect odd hi g t le (show j≤l+k by omega)
  have both (r) := down (stage.share odd hi d.toColumn g (by omega) bc r)
    (show j+1≤l+(k+1) by omega)
  have agree := d.toTrack.interp e odd many (by
    intro r hr
    have low := ((down (both t) (show j≤j+1 by omega)).symm.trans (y r hr).1).trans
      (down (both r) (by omega))
    have step := sw r low
    have ne : ¬Agree (l+1) c (B.x (E r)) :=
      fun x => (y r hr).2 (((both t).trans (step.2.mp x)).trans (both r).symm)
    have xb := (same_side step.1 bc.symm (fun e => nc e.symm)).resolve_left ne
    obtain ⟨Q,q,qr⟩ := e.as_column odd r
    rw [←qr]
    exact d.equal odd xb q r)
  exact ⟨G,g,by rw [agree,et]⟩

#print axioms Cluster.reflect
end Torus.Paired
