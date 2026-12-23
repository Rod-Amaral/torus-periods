import TorusFiveArborLedgerRadius
import TorusFiveArborBarrierShut
import TorusFiveArborChainExtra
namespace Torus.Pencil.Arbor.Depth.Ledger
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
open Torus.Chain Torus.Chain.Canopy Torus.Pencil.Arbor.Depth.Narrow
variable {E:Finset ℕ} {w₀:ℕ→ℤ}
variable {c s : ℕ}

theorem changeAxes (O:2<p) (H:Feasible p (m+1) (2*(m+1)+(c+1)) z)
    (Q:∀x<p^(m+1),load (m+1) (m+1+c) ρ z x=0)
    (M:Active (root p z)) (D:c≤b) (J:b≤m)
    (L:∀t:ℕ,m+2-b≤t → t≤m+1 → 2*t+(c+1)≤heightIndex p t):
    p+2*(b-c)*(p-1)≤p^(m+c-b+2):=by
  let v:=Torus.Chain.translate p (m+1+c) ρ z
  have B:Short p (m+1) (m+1+c+1) v:=(short_iff _).mpr
    (fun x X=>by unfold v;rw [shear_load,Q _ X])
  have A:root p v=root p z:=by
    apply root_eq (m:=m)
    intro x _
    rw [Int.modEq_iff_dvd]
    unfold v Torus.Chain.translate
    rw [sub_sub_cancel]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  have W:Feasible p (m+1) (2*(m+1)+(c+1)) v:=by
    rw [show 2*(m+1)+(c+1)=m+1+(m+1+c)+1 by omega] at H ⊢
    exact Torus.Chain.shear H ρ
  exact radius O W B (A.symm ▸ M) D J L

theorem at_one (O:2<p) (H:Feasible p (m+1) (2*(m+1)+1) z)
    (M:Active (root p z)) (J:p<2*m) (r:F):
    ∃x<p^(m+1),0<load (m+1) (m+1) r z x:=by
  by_contra! L
  have V:=changeAxes (c:=0) (b:=m) (ρ:=r) O H
    (fun x X=>Nat.eq_zero_of_le_zero (L x X)) M (Nat.zero_le _) le_rfl
    (fun _ _ _=>odd_index (by omega) O)
  rw [show m+0-m+2=2 by omega,Nat.sub_zero,sq] at V
  have Y:=Nat.mul_lt_mul_of_pos_right J (by omega:0<p-1)
  have Z:1+(p-1)=p:=by omega
  nlinarith [congrArg (p*·) Z]

theorem at_two (H:Feasible 3 (m+1) (2*(m+1)+2) z)
    (M:Active (root 3 z)) (J:65≤m+1) (r:ZMod 3):
    ∃x<3^(m+1),0<load (m+1) (m+1+1) r z x:=by
  by_contra! L
  have V:=changeAxes (b:=m-2) (c:=1) (ρ:=r) (by decide) H
    (fun x X=>Nat.eq_zero_of_le_zero (L x X)) M (by omega) (by omega)
    (fun _ _ _=>Fuse.Arbor.ternaryLower (by omega))
  rw [show m+1-(m-2)+2=5 by omega] at V
  omega

end Torus.Pencil.Arbor.Depth.Ledger
