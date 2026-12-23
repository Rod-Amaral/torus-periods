import TorusFiveArborClusterPress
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

def solid (p m:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop :=
  ∀i l α β:ZMod p,paint p (m+1) z (slot p m x i) α=paint p (m+1) z (slot p m x l) β

omit [Fact p.Prime] in
theorem solid_put : solid p (m+1) z (put i x) ↔ solid p m (child z i) x:=by
  simp only [solid,slot_put,paint_put]

theorem whole (U:(layout (m+1) (paint p (m+2) z) i).card≤1)
    (X:x<p^m):solid p m (child z i) x:=by
  unfold layout at U
  rw [Three.branch_eq] at U
  intro j l α β
  exact card_le_one.mp U _ (present (slot_lt X _) _ α) _ (present (slot_lt X _) _ β)

theorem base (H:Feasible p 2 n z) (K:Prefix p 2 1 z)
    (X:x<p^1) (Q:¬Torus.Tree.Active (paint p 1 z x)) (U:¬solid p 0 z 0):
    complete p 1 z x:=by
  let i:ZMod p:=x
  have E:put i 0=x:=by
    rw [put_zero]
    change (x:ZMod p).val=x
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by simpa using X:x<p)]
  rw [←E] at Q ⊢
  have J:∃l:F,∃α:F,paint p 1 z (put l 0) α≠paint p 1 z (put i 0) 0:=by
    by_contra! L
    apply U
    intro j k α β
    simpa [slot,put] using (L j α).trans (L k β).symm
  obtain ⟨l,α,V⟩:=J
  have N:l≠i:=by rintro rfl;exact Q ⟨α,0,V⟩
  have R:0<p^0:=by simp
  exact press H K R (first H Q) Q N (present R (sprig _ l) α) V

noncomputable def singles (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Finset ℕ:=
  (range (p^m)).filter fun x=>¬Torus.Tree.Active (paint p m z x)

noncomputable def blocks (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Finset ℕ:=
  (range (p^m)).filter (solid p m z)

noncomputable def deep (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Finset ℕ:=
  (range (p^m)).filter (complete p m z)

end Torus.Pencil.Arbor.Depth.Cluster
