import TorusFiveArborHarborMinor
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Harbor
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last

variable {S : ZMod p → Finset (ZMod p)} {C D : ZMod p}
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
open Torus.Pencil.Arbor.Depth.Tangent
open Torus.Pencil.Arbor.Depth.Cluster

open Torus.Pencil.Arbor.Depth.Narrow
variable {v₁ v₂ v₃ : ZMod p → ZMod p}
open Torus.Chain.Canopy Torus.Compression.Pivot.Majority.Rays.Fan.Tall

def row (p:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A i:ZMod p):Finset (ZMod p):=
  univ.filter (fun α=>paint p 1 z i.val α=A)

structure Pair (p:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A B:ZMod p):Prop where
  good:Feasible p 2 5 z
  flat:Prefix p 2 1 z
  ne:A≠B
  one:Shared 1 (paint p 1 z) A
  two:Shared 1 (paint p 1 z) B

theorem col (i:F):i.val<p^1:=by simpa using i.val_lt

theorem Pair.has (G:Pair p z A B) (i:F):∃α:F,α∈row p z A i:=by
  obtain ⟨α,X⟩:=G.one _ (col i)
  exact ⟨α,mem_filter.mpr ⟨mem_univ _,X⟩⟩

theorem Pair.base (G:Pair p z A B) (X:α∈row p z A i) (Y:β∈row p z A l):
    (p:ℤ)^2∣z (slot p 1 l.val β)-z (slot p 1 i.val α):=by
  exact equal_tint (G.flat _ (slot_lt (col i) α) _ (slot_lt (col l) β))
    ((mem_filter.mp Y).2.trans (mem_filter.mp X).2.symm)

theorem Pair.next (G:Pair p z A B) (X:α∈row p z A i) (Y:β∈row p z A i):
    (p:ℤ)^3∣z (slot p 1 i.val β)-z (slot p 1 i.val α):=by
  apply equal_tint (G.base X Y)
  by_contra C
  have I:β≠α:=by rintro rfl;exact C rfl
  let r:=slope (colorAt p 1 1 z i.val) α β
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr C) (sub_ne_zero.mpr I)
  have E:Full p 1 1 z r (slot p 1 i.val α) (slot p 1 i.val β):=by
    refine ⟨slot_exact I,?_⟩
    apply tint_match (U:=(β.val:ℤ)-α.val) (G.base X Y)
    · simp only [slot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow];ring
    simpa [r,slope,colorAt] using (div_mul_cancel₀
      (colorAt p 1 1 z i.val β-colorAt p 1 1 z i.val α) (sub_ne_zero.mpr I)).symm
  have Z:=Torus.Chain.Canopy.Last.missing G.good (fun _ x _ y=>G.flat _ (mem_range.mp x) _ (mem_range.mp y))
    (col i) (slot_lt (col i) β) E R (by decide) (by decide)
  exact G.ne ((Z.owns (by decide) G.one).choose_spec.2 B G.two).symm

end Torus.Pencil.Arbor.Depth.Harbor
