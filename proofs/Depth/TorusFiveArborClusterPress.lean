import TorusFiveArborClusterDirection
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

def complete (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):Prop :=
  ¬Torus.Tree.Active (paint p m z x) ∧ TogetherAt p m (m+1) z x

theorem pairOf (W:complete p m z x):Good p m m z x:=
  ⟨0,1,one_ne_zero,W.2 0 1⟩

theorem first (H:Feasible p (m+1) n z)
    (Q:¬Torus.Tree.Active (paint p m z x)):TogetherAt p m 1 z x:=by
  intro α β
  by_cases N:β=α
  · simp [N]
  exact equal_tint (H.lip (slot_exact N).1)
    (Classical.byContradiction (fun V=>Q ⟨β,α,V⟩))

theorem press (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (X:x<p^m) (U:TogetherAt p (m+1) (m+1) z (put i x))
    (Q:¬Torus.Tree.Active (paint p (m+1) z (put i x)))
    (N:l≠i) (B₀:B∈layout m (paint p (m+1) z) l)
    (D:B≠paint p (m+1) z (put i x) 0):
    complete p (m+1) z (put i x):=by
  let A:=paint p (m+1) z (put i x) 0
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr D) (sub_ne_zero.mpr N)
  refine ⟨Q,advance H (put_lt i X) U R ?_⟩
  intro α β J
  have P₁:=mem_rays.mp (toRay H K X R J)
  apply P₁.2.2 _ N
  have W:paint p (m+1) z (put i x) α=A:=Classical.byContradiction fun V=>Q ⟨α,0,V⟩
  rw [W,show A+r*(l-i)=B by
    dsimp only [r];rw [div_mul_cancel₀ _ (sub_ne_zero.mpr N)];ring]
  exact B₀

theorem climbs (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (X:x<p^m) (W:complete p m (child z i) x) (N:l≠i)
    (D:2≤(layout m (paint p (m+1) z) l).card):
    complete p (m+1) z (put i x):=by
  have E:paint p (m+1) z (put i x)=paint p m (child z i) x:=funext (paint_put m x i)
  have Q:¬Torus.Tree.Active (paint p (m+1) z (put i x)):=E.symm ▸ W.1
  have U:TogetherAt p (m+1) (m+1) z (put i x):=by
    intro α β
    rw [slot_put,slot_put,dy H.lip,show (m+1)+(m+1)=m+(m+1)+1 by omega,pow_succ']
    exact mul_dvd_mul_left _ (W.2 α β)
  obtain ⟨A,U₀,B,U₁,L⟩:=one_lt_card.mp D
  by_cases G₀:A=paint p (m+1) z (put i x) 0
  · exact press H K X U Q N U₁ (fun J=>L (G₀.trans J.symm))
  exact press H K X U Q N U₀ G₀

end Torus.Pencil.Arbor.Depth.Cluster
