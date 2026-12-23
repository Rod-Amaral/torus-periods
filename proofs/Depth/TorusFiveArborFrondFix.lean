import TorusFiveArborFringeAll
import TorusFiveArborBarrierRate
import TorusFiveArborBarrierCount
namespace Torus.Pencil.Arbor.Depth.Frond
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a d b x y k n t u m j q r e v w D K c : ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l h A B C : F} {f:ℕ → F}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Chain.Divide Torus.Chain.Canopy.Jump Torus.Chain.Canopy.Energy
variable {U:Finset ℕ}

open Torus.Pencil.Arbor.Depth.Fringe

variable {p:ℕ} [Fact p.Prime] {g:ℕ→ZMod p} {α:ZMod p}

theorem varies (E:Barren p D k a n z) (L:Locked p a t D z g α):
    ¬Solid p (a+1) g α:=by
  intro S
  obtain ⟨O,d,R,I,W⟩:=L
  have V:=W 1 one_ne_zero
  apply E.reject (t:=d) (k:=D-(d+1)) (r:=1) (by omega)
  · exact fun y Y w Z=>V.same y Y w Z (S y Y) (S w Z)
  · exact one_ne_zero
  · exact fun y Y=>V.clear y Y (S y Y)
  intro j J
  exact (O (d+1+j) (by omega) (by omega)).fill S

theorem fixed_child (H:Feasible p (a+2) n z) (T:Tint p (a+2) 0 z g)
    {o:ZMod p} (Y:y<p^(a+1)) (C:g (put o y)=α):Solid p (a+1) (g ∘ put o) α:=by
  intro u U
  apply Eq.trans _ C
  apply (T.diff (put_lt o U) (put_lt o Y)).mpr
  apply H.lip
  rw [dx,pow_one]
  exact dvd_mul_right _ _

theorem quiet (E:Barren p D k (a+1) (n+1) z) (L:Locked p (a+1) 0 D z g α)
    (T:Tint p (a+2) 0 z g) {o:ZMod p} (Y:y<p^(a+1)) (C:g (put o y)=α):
    Silent p a D (child z o):=by
  have S:=fixed_child E.good T Y C
  have M:Beyond p (a+1) g o α:=by
    by_contra V
    unfold Beyond at V
    push Not at V
    apply varies E L
    intro x X
    obtain ⟨l,u,U,rfl⟩:=breakdown X
    by_cases I:l=o
    · subst l;exact S _ U
    exact V _ I _ U
  obtain ⟨l,I,u,U,V⟩:=M
  apply spareChain (E.good.restrict o)
  rintro (_|d) J
  · exact (T.open_at E.good I U V).fill S
  exact ((L.1 (d+1) (by omega) J).down E.good.lip o).fill S

end Torus.Pencil.Arbor.Depth.Frond
