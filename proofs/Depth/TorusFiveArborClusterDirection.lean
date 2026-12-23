import TorusFiveArborTangentExample
namespace Torus.Pencil.Arbor.Depth.Cluster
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
variable {a₁ r₁ : ZMod p → ZMod p}
local instance : Fact (Nat.Prime 5):=⟨by decide⟩
variable {α β γ ξ η : ZMod p} {g : ℕ → ZMod p → ZMod p}
open Torus.Pencil.Arbor.Depth.Orders
open Torus.Compression.Pivot.Majority.Rays.Fan
local notation "sprig" => Torus.Chain.Canopy.Last.branch
variable {P W : Finset (ZMod p)}
local notation "V5"=>ZMod 5
variable {G:ℕ→ZMod 5→ZMod 5}
variable {q₁ q₂ : ℕ→Prop}
open Torus.Pencil.Arbor.Depth.Tangent

def TogetherAt (p m d:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop:=
  ∀α β:ZMod p,(p:ℤ)^(m+d)∣z (slot p m x β)-z (slot p m x α)

def colorAt (p m d:ℕ) (z:ℕ→ℤ) (x:ℕ) (α:ZMod p):ZMod p:=
  tint p (m+d) z (slot p m x α)

theorem direction (U:TogetherAt p m d z x) (N:β≠α)
    (Q:slope (colorAt p m d z x) α β=ρ):
    Full p m d z ρ (slot p m x α) (slot p m x β):=by
  refine ⟨slot_exact N,?_⟩
  apply tint_match (U:=(β.val:ℤ)-α.val) (U α β)
  · simp only [slot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow];ring
  simpa [colorAt] using (div_eq_iff (sub_ne_zero.mpr N)).mp Q

theorem distinct (H:Feasible p (m+1) n z) (X:x<p^m) (U:TogetherAt p m d z x)
    (α:F):Set.InjOn (slope (colorAt p m d z x) α) ↑(outside (colorAt p m d z x) α):=by
  intro β B γ C R
  by_contra Q
  have B':β≠α:=fun N=>(mem_filter.mp B).2 (N ▸ rfl)
  have C':γ≠α:=fun N=>(mem_filter.mp C).2 (N ▸ rfl)
  exact separate H X (slope_ne B) Q (direction U B' rfl) (direction U C' rfl) R

theorem advance (H:Feasible p (m+1) n z) (X:x<p^m) (U:TogetherAt p m d z x)
    (R:ρ≠0)
    (N:∀α β:F, ¬Full p m d z ρ (slot p m x α) (slot p m x β)):
    TogetherAt p m (d+1) z x:=by
  intro α β
  apply equal_tint (U α β)
  by_contra Q
  have A:Torus.Tree.Active (colorAt p m d z x):=⟨β,α,Q⟩
  obtain ⟨a,b,B,S₀⟩:=all_slopes A (distinct H X U) R
  have B':b≠a:=fun V=>(mem_filter.mp B).2 (V ▸ rfl)
  exact N a b (direction U B' S₀)

end Torus.Pencil.Arbor.Depth.Cluster
