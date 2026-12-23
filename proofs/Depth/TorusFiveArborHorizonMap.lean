import TorusFiveArborHorizonSpread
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

noncomputable section

def ray (p m:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (i l α β:ZMod p) (x y:ℕ):ZMod p:=
  (tint p (m+2) z (slot p (m+1) x α)-tint p (m+2) z (slot p (m+1) y β))/(i-l)

theorem Table.from_row (T:Table p (m+1) z A B) (X:x∈tags p m i)
    (Y:y∈tags p m l) (I:i≠l) (U:α∈pool p (m+1) z A x) (V:β∈pool p (m+1) z A y):
    ray p m z i l α β x y∈visit p (m+1) z A y:=by
  have W:=mem_range.mp (tags_in _ _ X)
  have L:=mem_range.mp (tags_in _ _ Y)
  refine mem_filter.mpr ⟨mem_univ _,slot p (m+1) x α,?_⟩
  have R:=T.guest L W V (step0 Y X) (β:=α) (by omega) (sub_ne_zero.mpr I)
    (by rw [Nat.zero_add];exact T.first L W V U)
  rw [Nat.zero_add] at R
  exact R

theorem restore (X:x∈tags p m i) (Y:y∈tags p m i)
    (V:((y/p:ℕ):F)=((x/p:ℕ):F)) (D:y/p/p=x/p/p):y=x:=by
  obtain ⟨u,_,rfl⟩:=mem_image.mp X
  obtain ⟨v,_,rfl⟩:=mem_image.mp Y
  rw [put_div,put_div] at V D
  have K:=congrArg ZMod.val V
  rw [ZMod.val_natCast,ZMod.val_natCast] at K
  have L:=Nat.mod_add_div v p
  rw [K,D,Nat.mod_add_div] at L
  rw [L]

end

end Torus.Pencil.Arbor.Depth.Horizon
