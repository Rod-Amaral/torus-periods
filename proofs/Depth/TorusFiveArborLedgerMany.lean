import TorusFiveArborLedgerExtension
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

theorem price_root (O:2<p) (H:Feasible p (m+1) (2*(m+1)+1) z)
    (B:Short p (m+1) (m+1+1) z) (M:Active (root p z)) (N:l≠i)
    (C:root p z l=root p z i):
    (p+m*(p-1))*(part (root p z) i).card≤p*(p+1):=by
  let T:=part (root p z) i
  let U:=T ×ˢ range (p^m)
  let g₀:=fun w:F×ℕ=>put w.1 w.2
  have I:Set.InjOn g₀ ↑U:=by
    rintro ⟨j,x⟩ _ ⟨k,y⟩ _ Q
    apply Prod.ext
    · simpa only [g₀,put_cast] using congrArg (fun x:ℕ=>(x:F)) Q
    simpa only [g₀,put_div] using congrArg (fun x:ℕ=>x/p) Q
  have L:U.image g₀⊆range (p^(m+1)):=by
    intro w W
    obtain ⟨⟨j,x⟩,Y,rfl⟩:=mem_image.mp W
    exact mem_range.mpr (put_lt j (mem_range.mp (mem_product.mp Y).2))
  have P₀:0<p^m:=Nat.pow_pos (prime p).pos
  have D:∀x∈U.image g₀,(p:ℤ)^(m+1)∣z x-z (put i 0):=by
    intro x X
    obtain ⟨⟨j,u⟩,Y,rfl⟩:=mem_image.mp X
    obtain ⟨J,U₀⟩:=mem_product.mp Y
    by_cases Q:j=i
    · subst j
      have R:=reunion O H B M N C
      have V:=dvd_sub (R 0 P₀ 0 P₀) (R u (mem_range.mp U₀) 0 P₀)
      rw [sub_sub_sub_cancel_left] at V
      exact V
    exact reunion O H B M Q (mem_part.mp J) _ P₀ _ (mem_range.mp U₀)
  apply price H B L
  · intro x X y Y
    have V:=dvd_sub (D y Y) (D x X)
    rwa [sub_sub_sub_cancel_right] at V
  rw [card_image_of_injOn I,card_product,card_range]

theorem length (O:2<p) (H:Feasible p (m+1) (2*(m+1)+1) z)
    (B:Short p (m+1) (m+1+1) z) (M:Active (root p z)):2*m≤p:=by
  obtain ⟨i,l,N,C⟩:=Torus.Pencil.repeats O (a:=m) (z:=z) ⟨H.lip,H.free⟩
  have T:1<(part (root p z) i).card:=one_lt_card.mpr
    ⟨l,mem_part.mpr C,i,mem_part.mpr rfl,N⟩
  have W:=(Nat.mul_le_mul_left _ (show 2≤_ from T)).trans (price_root O H B M N C)
  have V:1+(p-1)=p:=by omega
  apply Nat.le_of_mul_le_mul_right _ (by omega:0<p-1)
  nlinarith [congrArg (p*·) V]

end Torus.Pencil.Arbor.Depth.Ledger
