import TorusFivePeakOpen
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d k t:ℕ} {i l A:ZMod p} {f:ℕ→ZMod p}

inductive Trail (p a:ℕ) [Fact p.Prime] (A:ZMod p) : ℕ → (ℕ→ZMod p) → Prop
  | fork {f:ℕ→ZMod p} {i l B:ZMod p} (ne:A≠B) (li:l≠i)
      (fix:∀ x<p^(a+1), f (put i x)=A) (alt:∀ y<p^(a+1), f (put l y)=B) :
      Trail p a A 0 f
  | up {t:ℕ} {f:ℕ→ZMod p} {i l:ZMod p} {y:ℕ} (li:l≠i) (hy:y<p^(a+t+2))
      (ne:f (put l y)≠A) (next:Trail p a A t (f ∘ put i)) :
      Trail p a A (t+1) f

theorem Trail.cost (ha:0<a) (tr:Trail p a A t f)
    (v:Tint p (a+t+2) (d+t) z f) (h:Feasible p (a+t+2) n z)
    (extra:∀ j<k, RoomAt p (a+t+1) (d+t+1+j) z f A) :
    heightIndex p (a+1)+d+2+2*t+k≤n := by
  induction tr generalizing z n k with
  | @fork f i l B ne li fix alt =>
    simp only [mul_zero,add_zero]
    apply v.price ha h ne li fix alt
    intro j hj
    exact ((extra j hj).down h.lip i).fill fix
  | @up t f i l y li hy ne next ih =>
    by_contra! no
    let m := heightIndex p (a+1)+d+2+2*t+k
    have big := h.raise_height (b:=m+1) (by unfold m;omega)
    have top := v.open_at h li hy ne
    have step : ∀ j<k+1, RoomAt p (a+t+1) (d+t+1+j) (child z i) (f ∘ put i) A := by
      rintro (_|j) hj
      · exact top
      rw [show d+t+1+j.succ=d+t.succ+1+j by omega]
      exact (extra j (by omega)).down h.lip i
    have g := ih (v.down h.lip i) (big.restrict i) step
    unfold m at g
    omega

theorem Trail.height (ha:0<a) (tr:Trail p a A t f)
    (v:Tint p (a+t+2) (d+t) z f) (h:Feasible p (a+t+2) n z) :
    heightIndex p (a+1)+d+2+2*t≤n :=
  tr.cost (k:=0) ha v h (by intro j hj;omega)

#print axioms Trail.height
end Torus.Pencil
