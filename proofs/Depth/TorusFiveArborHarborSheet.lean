import TorusFiveArborHarborShade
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

def Aligned (p:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A:ZMod p) (v:ZMod p→ZMod p):Prop:=
  ∀i:ZMod p,∀α∈row p z A i, tint p 2 z (slot p 1 i.val α)=v i

theorem Pair.pick (G:Pair p z A B):∃v:F→F,Aligned p z A v:=by
  choose q Q using G.has
  exact ⟨fun i=>tint p 2 z (slot p 1 i.val (q i)),
    fun i α X=>sameDigit (m:=2) (G.next (Q i) X)⟩

theorem shift (i l:F):Shift p 0 i.val l.val (l-i):=
  ⟨(l.val:ℤ)-i.val,by simp,by simp⟩

theorem away (I:l≠i) (α β:F):slot p 1 l.val β≠slot p 1 i.val α:=by
  intro E
  have K:=((shift i l).slots (by decide:0<1) α β).exact (sub_ne_zero.mpr I)
  exact K.2 (by rw [E];simp)

theorem Pair.reaches (G:Pair p z A B) (D:Aligned p z A v₁)
    (I:l≠i) (X:α∈row p z A i) (Y:β∈row p z A l) (E:slope v₁ i l=ρ):
    meets 2 2 z ρ (slot p 1 i.val α) (slot p 1 l.val β):=by
  apply ((shift i l).slots (by decide:0<1) α β).meets (sub_ne_zero.mpr I) (by decide) (G.base X Y)
  rw [Nat.zero_add,D _ _ X,D _ _ Y]
  exact (sub_eq_iff_eq_add'.mp ((div_eq_iff (sub_ne_zero.mpr I)).mp E))

end Torus.Pencil.Arbor.Depth.Harbor
