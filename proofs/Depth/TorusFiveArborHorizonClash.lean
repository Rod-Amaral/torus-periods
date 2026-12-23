import TorusFiveArborHorizonCount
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

theorem Majority.impossible (G:Majority p m z A B k) (M:0<m):False:=by
  obtain ⟨i,⟨x,X⟩,Q⟩:=G.some_tight
  obtain ⟨l,I,y,Y⟩:=G.twice i
  have P:=G.filled X
  obtain ⟨U,L⟩:=mem_filter.mp Y
  have O:=G.odd
  have V:=G.size
  have D:=G.toTable.slots (mem_range.mp (tags_in _ _ U)) (by omega)
  have K:=G.count M Q U I.symm
  have E:2*#(visit p (m+1) z A y)≤p:=by omega
  have S:=Nat.mul_le_mul_right (p^(m-1)) E
  rw [←pow_succ',Nat.sub_add_cancel M,mul_assoc] at S
  omega

theorem Table.impossible (T:Table p (m+1) z A B) (M:0<m):False:=by
  obtain ⟨k,K⟩:=(prime p).odd_of_ne_two (by have:=T.size;omega)
  rcases T.more with V|V
  · exact Majority.impossible (k:=k) ⟨T,K,V⟩ M
  exact Majority.impossible (k:=k) ⟨T.swap,K,V⟩ M

end

end Torus.Pencil.Arbor.Depth.Horizon
