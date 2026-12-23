import TorusFiveArborHorizonFlow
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

def external (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A:ZMod p) (x y:ℕ) (r:ZMod p):Prop:=
  y<p^(m+1) ∧ (∀β:ZMod p,y≠slot p m x β) ∧
  ∀α∈pool p m z A x,meets (m+1) (m+1) z r (slot p m x α) y

noncomputable def visit (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (A:ZMod p) (x:ℕ):Finset (ZMod p):=
  univ.filter (fun r=>∃y,external p m z A x y r)

theorem Table.guest (T:Table p m z A B) (X:x<p^m) (Y:y<p^m)
    (U:α∈pool p m z A x) (Q:Shift p j x y ξ) (J:j<m) (N:ξ≠0)
    (Z:(p:ℤ)^(j+(m+1))∣z (slot p m y β)-z (slot p m x α)):
    external p m z A x (slot p m y β)
      ((tint p (j+(m+1)) z (slot p m y β)-tint p (j+(m+1)) z (slot p m x α))/ξ):=by
  refine ⟨slot_lt Y _,?_,?_⟩
  · intro γ D
    exact ((Q.slots J γ β).exact N).2 (by rw [D];simp)
  intro γ C
  have E:(p:ℤ)^(j+(m+1)+1)∣z (slot p m x γ)-z (slot p m x α):=
    (pow_dvd_pow _ (by omega:j+(m+1)+1≤m+(m+1))).trans (T.same X U C le_rfl)
  apply (Q.slots J γ β).meets N (by omega)
  · have V:=dvd_sub Z ((pow_dvd_pow _ (Nat.le_succ _)).trans E)
    rwa [sub_sub_sub_cancel_right] at V
  rw [sameDigit E,div_mul_cancel₀ _ N]
  ring

theorem Table.slots (T:Table p m z A B) (X:x<p^m)
    (C:3≤#(pool p m z A x)):
    #(pool p m z A x)+#(visit p m z A x)≤p:=by
  have O:=T.size
  have K:Shows (pool p m z A x) (visit p m z A x)ᶜ (colorAt p m (m+1) z x):=by
    intro α U β V I
    apply mem_compl.mpr
    intro Z
    obtain ⟨y,Y,L,R⟩:=(mem_filter.mp Z).2
    exact (span I (T.same X U V le_rfl)).alone T.good (slot_lt X _) (slot_lt X _) Y
      (L β) (.inr (by omega)) (R _ U)
  have :=(T.sharp X).many K (by omega) C
  rw [card_compl,ZMod.card] at this
  omega

end Torus.Pencil.Arbor.Depth.Horizon
