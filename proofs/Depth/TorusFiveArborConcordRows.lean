import TorusFiveArborShapes
import TorusFiveArborConcordDeep
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p

theorem entry_silent (H:Feasible p (a+3) (n+3) z)
    (flat:¬Active (root p z)) (V:Active (root p (child z i)))
    (li:l≠i) (other:Active (root p (child z l))) (j:ZMod p):
    Silent p a 2 (child (child z i) j):=by
  have U:=H.restrict i
  have Q:=no_second U.lip U.free V j
  have T:=entryQuiet H flat V li other j
  rintro x X (_|d) L r R
  · exact Q x X r (mem_units.mpr R)
  rw [shift_load (Lip.sub U.lip j) Q d r X,show d=0 by omega]
  exact T x X r (mem_units.mpr R)

open Torus.Pencil.Fuse.Arbor

theorem two_rows_limit {i l:ZMod 3} {c K:ℕ} (H:Feasible 3 (a+3) (2*(a+3)+c) z)
    (flat:¬Active (root 3 z)) (V:Varies z i) (li:l≠i) (W:Varies z l)
    (ha:0<a) (kp:0<K) (ks:K≤a+1)
    (bound:∀v:ℕ,K≤v → v≤a+1 → 2*v+c≤heightIndex 3 v):
    3+2*(a+1)<4*3^(3*(K-1+c)+4):=by
  have Y:=bound (a+1) ks le_rfl
  have H' :=H.raise_height (show 2*(a+3)+c≤heightIndex 3 (a+1)+4 by omega)
  obtain ⟨j,k,kj,R⟩:=(H'.restrict i).duplicate (by decide)
  obtain ⟨j,k,kj,B⟩:=onePair ha H' flat V li W kj R.symm
  have M:Match 3 (a+1) 2 (child z i) j k:=by
    intro x X y T
    have Q:=(B j (.inl rfl) x X).trans (B k (.inr rfl) y T).symm
    rw [Int.modEq_iff_dvd,dy H.lip,pow_succ'] at Q
    have U:=(mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp Q
    exact dvd_trans (pow_dvd_pow _ (show 2≤3 by decide)) U
  rw [show 2*(a+3)+c=2*(a+1)+c+2+1+1 by omega] at H
  exact deep_limit M (H.restrict i) kj (by decide) kp ks bound
    (entry_silent H flat V li W j) (entry_silent H flat V li W k)
end Torus.Pencil.Arbor.Depth
