import TorusFiveArborPaletteCost
import TorusFiveArborLevelReserveRow
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

open Torus.Pencil.Arbor Torus.Pencil.Arbor.Depth

def Early (m c:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<3^(m+1),∃d≤c,∃r:ZMod 3,r≠0 ∧ 0<load (m+1) d r z x

theorem early (H:Feasible 3 (m+1) (m+1+(c+m)+1) z):Early m c z:=by
  intro x X
  by_contra! L
  let T:=range (c+1) ×ˢ units 3
  let S:=Allowed 3 (c+m+1) \ T
  have B:T⊆Allowed 3 (c+m+1):=by
    rintro ⟨d,r⟩ W
    obtain ⟨A,U⟩:=mem_product.mp W
    exact allowed_iff.mpr ⟨lt_of_lt_of_le (mem_range.mp A) (by omega),.inl (mem_units.mp U)⟩
  let P (w:ℕ×ZMod 3):=load (m+1) w.1 w.2 z x
  have V:(∑w∈T,P w)=0:=by
    apply sum_eq_zero
    rintro ⟨d,r⟩ W
    obtain ⟨A,U⟩:=mem_product.mp W
    exact Nat.eq_zero_of_le_zero (L d (Nat.le_of_lt_succ (mem_range.mp A)) r (mem_units.mp U))
  have M (w:ℕ×ZMod 3) (W:w∈S):P w≤3^m:=by
    obtain ⟨lt,side⟩:=allowed_iff.mp (mem_sdiff.mp W).1
    rcases side with A|A
    · exact load_any H.free X A
    exact top_limit H.free (by omega) X _
  have E:=card_sdiff_add_card_eq_card B
  rw [allowed_size (by omega),show T.card=(c+1)*(3-1) by simp [T,units_card]] at E
  have R:S.card=m*2+1:=by unfold S; omega
  have G:(m+1)*(3-1)*3^m≤∑w∈Allowed 3 (c+m+1),P w:=atom_total H.lip _ _ _
  rw [←sum_sdiff B,V,add_zero] at G
  have U:=G.trans (sum_le_card_nsmul S P (3^m) M)
  rw [smul_eq_mul,R] at U
  have Z:=Nat.le_of_mul_le_mul_right U (by positivity)
  omega

end Three

end Last

end Torus.Chain.Canopy
