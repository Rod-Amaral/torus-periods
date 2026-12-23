import TorusFiveArborHarborSizes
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

theorem Pair.not_duo (G:Pair p z A B) (O:5≤p) (M:Duo p z A B):False:=by
  obtain ⟨k,E⟩:=(prime p).odd_of_ne_two (by omega)
  have V:Pair p z B A:=⟨G.good,G.flat,G.ne.symm,G.two,G.one⟩
  have P:(univ:Finset F)⊆bigRows p (row p z A) ∪ bigRows p (row p z B):=by
    intro i I
    have H:=cover M i
    simp only [mem_union,bigRows,mem_filter,mem_univ,true_and]
    omega
  have Y:=(card_le_card P).trans (card_union_le _ _)
  rw [card_univ,ZMod.card] at Y
  have :=G.small O
  have :=V.small O
  omega

theorem mixed (O:5≤p) (H:Feasible p 2 5 z) (K:Prefix p 2 1 z)
    (M:Duo p z A B) (i:F):Active (paint p 1 z i.val):=by
  by_contra Q
  have J:i+1≠i:=by simp
  have N (α:F):paint p 1 z (i+1).val α≠paint p 1 z i.val 0:=by
    intro E
    exact J (ZMod.val_injective p (isolated (m:=0) (by omega) H K (col i) Q (col (i+1)) E))
  have U (a b:F):paint p 1 z (i+1).val a=paint p 1 z (i+1).val b:=by
    have N₁:=N a
    have N₂:=N b
    have E₁:=M i 0
    have E₂:=M (i+1) a
    have E₃:=M (i+1) b
    grind only
  have V:i+1+1≠i:=by
    intro E
    have L:(2:F)=0:=by linear_combination E
    have V:=congrArg ZMod.val (show ((2:ℕ):ZMod p)=0 by simpa using L)
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:2<p),ZMod.val_zero] at V
    omega
  have R:paint p 1 z (i+1+1).val 0≠paint p 1 z i.val 0:=
    fun E=>V (ZMod.val_injective p (isolated (m:=0) (by omega) H K (col i) Q (col (i+1+1)) E))
  have Y:paint p 1 z (i+1+1).val 0≠paint p 1 z (i+1).val 0:=by
    intro E
    have W:¬Active (paint p 1 z (i+1).val):=by
      rintro ⟨a,b,L⟩;exact L (U a b)
    have :=ZMod.val_injective p (isolated (m:=0) (by omega) H K (col (i+1)) W (col (i+1+1)) E)
    simp at this
  have :=N 0
  have E₁:=M i 0
  have E₂:=M (i+1) 0
  have E₃:=M (i+1+1) 0
  grind only

end Torus.Pencil.Arbor.Depth.Harbor
