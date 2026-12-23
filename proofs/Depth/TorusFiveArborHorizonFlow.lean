import TorusFiveArborHorizonPool
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Horizon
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
open Torus.Pencil.Arbor.Depth.Harbor

theorem span (I:β≠α) (Z:(p:ℤ)^(m+d)∣z (slot p m x β)-z (slot p m x α)):
    Full p m d z (slope (colorAt p m d z x) α β) (slot p m x α) (slot p m x β):=by
  refine ⟨slot_exact I,?_⟩
  apply tint_match (U:=(β.val:ℤ)-α.val) Z
  · simp only [slot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow];ring
  simpa [slope,colorAt] using (div_mul_cancel₀
    (colorAt p m d z x β-colorAt p m d z x α) (sub_ne_zero.mpr I)).symm

theorem Table.same (T:Table p m z A B) (X:x<p^m)
    (U:α∈pool p m z A x) (V:β∈pool p m z A x) (L:d≤m):
    (p:ℤ)^(m+(d+1))∣z (slot p m x β)-z (slot p m x α):=by
  induction d with
  | zero=>exact T.first X X U V
  | succ d ih=>
    have H:=ih (by omega)
    apply equal_tint H
    by_contra C
    have I:β≠α:=by rintro rfl;exact C rfl
    have R:slope (colorAt p m (d+1) z x) α β≠0:=
      div_ne_zero (sub_ne_zero.mpr C) (sub_ne_zero.mpr I)
    have W:=Torus.Chain.Canopy.Last.missing T.good
      (fun _ x _ y=>T.flat _ (mem_range.mp x) _ (mem_range.mp y))
      X (slot_lt X _) (span I H) R (by omega) L
    exact T.ne ((W.owns (by omega) T.one).choose_spec.2 B T.two).symm

theorem Table.sharp (T:Table p m z A B) (X:x<p^m):
    Sharp (pool p m z A x) (colorAt p m (m+1) z x):=by
  intro α U β Y γ Z L
  obtain ⟨D,V⟩:=mem_erase.mp Y
  obtain ⟨N,W⟩:=mem_erase.mp Z
  by_contra C
  have E:=span N (T.same X U W le_rfl)
  rw [←L] at E
  exact (span D (T.same X U V le_rfl)).alone T.good (slot_lt X α) (slot_lt X β)
    (slot_lt X γ) ((slot_inj (prime p).pos x m).ne (Ne.symm C))
    (.inr (by omega)) ⟨m,by omega,E⟩

end Torus.Pencil.Arbor.Depth.Horizon
