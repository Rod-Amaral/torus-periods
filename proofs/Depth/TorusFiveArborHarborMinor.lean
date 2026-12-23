import TorusFiveArborHarborRoute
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

theorem View.minority (V:View p S v₁) (O:5≤p):2*#(bigRows p S)≤p:=by
  by_contra! R
  obtain ⟨W,M,L⟩:=exists_subset_card_eq (show p/2+1≤#(bigRows p S) by omega)
  obtain ⟨i,I,j,J,N⟩:=one_lt_card.mp (show 1<#W by omega)
  have D:#(Wᶜ)=p-#W:=by rw [card_compl,ZMod.card]
  obtain ⟨l,X,h,Y,K⟩:=one_lt_card.mp (show 1<#(Wᶜ) by omega)
  have U:=mem_compl.mp X
  have B:=mem_compl.mp Y
  have T (a:F) (A:a∈W):slope v₁ h a=slope v₁ h l:=
    turn (fun E=>U (E.symm ▸ A)) (fun E=>B (E.symm ▸ A)) K (V.meet M (by omega) A U B)
  exact V.separate h i j (M I) (M J) (fun E=>B (E ▸ I)) (fun E=>B (E ▸ J)) N
    ((T i I).trans (T j J).symm)

end Torus.Pencil.Arbor.Depth.Harbor
