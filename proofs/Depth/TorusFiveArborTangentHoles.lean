import TorusFiveArborTangentColors
namespace Torus.Pencil.Arbor.Depth.Tangent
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

def Bleached (S:F→Finset F) (P:Finset F) : Finset F:=
  univ.filter (fun i=>(S i).card<P.card)

theorem mem_bleached: i∈Bleached S P ↔ (S i).card<P.card:=by simp [Bleached]

theorem many (K:∀i:F,S i⊆P) (M:Private S i A ρ):
    P.card≤((Bleached S P).erase i).card+1:=by
  have B:A∈P:=K i M.2.1
  let f:=fun a:F=>(a-A)/ρ+i
  have L:(P.erase A).card≤((Bleached S P).erase i).card:=by
    apply card_le_card_of_injOn f
    · intro a X
      obtain ⟨N,U⟩:=mem_erase.mp X
      have Y:f a≠i:=fun E=>div_ne_zero (sub_ne_zero.mpr N) M.1 (add_right_cancel (E.trans (zero_add i).symm))
      refine mem_erase.mpr ⟨Y,mem_bleached.mpr (lt_of_not_ge ?_)⟩
      intro G
      apply M.2.2 (f a) Y
      rw [eq_of_subset_of_card_le (K _) G,show A+ρ*(f a-i)=a by
        dsimp only [f];rw [add_sub_cancel_right,mul_div_cancel₀ _ M.1];ring]
      exact U
    intro a _ b _ E
    have Q:(a-A)/ρ=(b-A)/ρ:=add_right_cancel E
    rw [div_left_inj₀ M.1] at Q
    simpa using congrArg (fun u:F=>u+A) Q
  rw [card_erase_of_mem B] at L
  omega

theorem two_rows (N:h≠i) (X:h∉W) (Y:i∉W)
    (M:∀j∈W,∃A r,Private S j A r):
    W.card ≤ (p-(S h).card)*(p-(S i).card):=by
  choose! a₁ r₁ E using M
  let T:=(univ \ S h) ×ˢ (univ \ S i)
  have L:W.card≤T.card:=by
    apply card_le_card_of_injOn (fun j=>(rayAt a₁ r₁ h j,rayAt a₁ r₁ i j))
    · intro j J
      exact mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(E j J).2.2 h
        (by rintro rfl;exact X J)⟩,mem_sdiff.mpr ⟨mem_univ _,(E j J).2.2 i
        (by rintro rfl;exact Y J)⟩⟩
    intro j J k U Q
    by_contra V
    exact N ((E j J).unique (E k U) V (congrArg Prod.fst Q) (congrArg Prod.snd Q))
  simpa only [T,card_product,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card] using L

end Torus.Pencil.Arbor.Depth.Tangent
