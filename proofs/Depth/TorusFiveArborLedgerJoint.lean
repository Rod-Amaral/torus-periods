import TorusFiveArborLedgerMany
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

theorem attach (c:ℕ) (O:2<p) (H:Feasible p (m+1) (2*(m+1)+(c+1)) z)
    (B:Short p (m+1) (m+1+c+1) z) :
    ∃w:ℕ→ℤ,Feasible p (m+2) (2*(m+2)+(c+1)) w ∧
    ∀x<p^(m+1),w x ≡ z x [ZMOD (p:ℤ)^(m+1)]:=by
  obtain ⟨v,V⟩:=attained p (by decide:0<1)
  rw [onePrice O] at V
  rw [show 2*(m+1)+(c+1)=(m+1)+(m+1+c)+1 by omega] at H
  refine ⟨Torus.Chain.join p (m+1) (m+1+c+1) z v,?_,?_⟩
  · rw [show 2*(m+2)+(c+1)=(m+1)+(m+1+c)+1+1+1 by omega]
    exact prepend H B (b:=1) V (by decide)
  intro x X
  have E:=leading (a:=m+1) (d:=m+1+c+1) (z:=z) (w:=v) (p:=p) x
  rw [Nat.mod_eq_of_lt X] at E
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (by omega)) E


theorem combined (R:Match p m (b+1) z i l) (N:l≠i):
    ∃E:Finset ℕ,E⊆range (p^(m+1)) ∧ Together p (b+1) z E ∧
      E.card=2*p^m:=by
  let T:Finset F:={i,l}
  let U:=T ×ˢ range (p^m)
  let g₀:=fun w:F×ℕ=>put w.1 w.2
  have I:Set.InjOn g₀ ↑U:=by
    rintro ⟨j,x⟩ _ ⟨k,y⟩ _ Q
    apply Prod.ext
    · simpa only [g₀,put_cast] using congrArg (fun x:ℕ=>(x:F)) Q
    simpa only [g₀,put_div] using congrArg (fun x:ℕ=>x/p) Q
  have P₀:0<p^m:=Nat.pow_pos (prime p).pos
  have D:∀x∈U.image g₀,(p:ℤ)^(b+1)∣z x-z (put i 0):=by
    intro x X
    obtain ⟨⟨j,u⟩,Y,rfl⟩:=mem_image.mp X
    obtain ⟨J,U₀⟩:=mem_product.mp Y
    rcases mem_insert.mp J with rfl|Q
    · have V:=dvd_sub (R 0 P₀ 0 P₀) (R u (mem_range.mp U₀) 0 P₀)
      rw [sub_sub_sub_cancel_left] at V
      exact V
    have Q':j=l:=mem_singleton.mp Q
    subst j
    exact R _ P₀ _ (mem_range.mp U₀)
  refine ⟨U.image g₀,?_,?_,?_⟩
  · intro w W
    obtain ⟨⟨j,x⟩,Y,rfl⟩:=mem_image.mp W
    exact mem_range.mpr (put_lt j (mem_range.mp (mem_product.mp Y).2))
  · intro x X y Y
    have V:=dvd_sub (D y Y) (D x X)
    rwa [sub_sub_sub_cancel_right] at V
  rw [card_image_of_injOn I,card_product,card_range,show T.card=2 from card_pair N.symm]

end Torus.Pencil.Arbor.Depth.Ledger
