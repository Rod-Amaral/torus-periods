import TorusFiveArborNarrowGuard
import TorusFiveArborBarrierShut
namespace Torus.Pencil.Arbor.Depth.Narrow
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
open Torus.Pencil.Arbor.Depth.Cluster

theorem Guard.outer (G₀:Guard p (m+1) z (put i x))
    (N:l≠i) (Y:y<p^m) (β:F):
    ¬(p:ℤ)^((m+1)+1)∣z (slot p (m+1) (put l y) β)-z (slot p (m+1) (put i x) 0):=by
  simpa only [zero_add] using G₀ _ (put_lt l Y) 0 (by omega) _
    (sub_ne_zero.mpr N) (Shift.put_diff i l x y) β

theorem Guard.empty (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (X:x<p^m) (G₀:Guard p (m+1) z (put i x)) (R:ρ≠0):
    load (m+1) (m+1) ρ (child z i) (slot p m x 0)=0:=by
  obtain ⟨f,T⟩:=K.tint
  let A:=f (put i (slot p m x 0))
  have M:∀l:F,l≠i → ∀y<p^(m+1),f (put l y)≠A:=by
    intro l L y Y V
    have D:=(T.diff (put_lt i (slot_lt X (0:F))) (put_lt l Y)).mp (Eq.symm V)
    obtain ⟨u,U,β,rfl⟩:=split_slot Y
    rw [←slot_put,←slot_put] at D
    exact G₀.outer L U β D
  exact (close_child H T M ρ R).clear _ (slot_lt X _) rfl

theorem Guard.down (H:Feasible p (m+2) n z) (K:Prefix p (m+2) (m+1) z)
    (X:x<p^m) (G₀:Guard p (m+1) z (put i x)):Guard p m (child z i) x:=by
  intro y Y j J r R Q β T
  have E:=(Q.slots J 0 β).exact R
  obtain ⟨d,D,s,_,M⟩:=allocate E T 0
  rw [show d=0 by omega,zero_add] at M
  by_cases Z:s=0
  · subst s
    have V:=beyond M
    apply G₀ _ (put_lt i Y) (j+1) (by omega) r R (Q.put_same i) β
    rw [slot_put,slot_put,dy H.lip,
      show j+1+(m+1+1)=j+(m+1+1)+1 by omega,pow_succ']
    exact mul_dvd_mul_left _ V
  have L:=G₀.empty H K X Z
  let w:=fun v:ℕ=>wt (m+1) (m+1) s ((v:ℤ)-slot p m x 0)
    (child z i v-child z i (slot p m x 0))
  have V:=single_le_sum (f:=w) (fun _ _=>Nat.zero_le _)
    (mem_range.mpr (slot_lt Y β))
  rw [show (∑v∈range (p^(m+1)),w v)=0 from L] at V
  dsimp only [w] at V
  rw [wt_exact s _ (by omega:j<m+1) E,ite_eq_left M.2] at V
  exact (Nat.pow_pos (prime p).pos).not_ge V

end Torus.Pencil.Arbor.Depth.Narrow
