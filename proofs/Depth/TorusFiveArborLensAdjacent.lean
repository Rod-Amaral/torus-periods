import TorusFiveArborCanopyStrict
import TorusFiveArborBranchRayGain
namespace Torus.Pencil.Arbor.Depth.Lens
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}

theorem adjacent (P:0<s) (J:s≤m+1)
    (V:∀w∈U,w<3^(m+2) ∧ (w:F)=r) (K:3^m<U.card):
    ∃q∈U,∃q'∈U,Exact 3 s ((q':ℤ)-q):=by
  let B:=(range (3^s)).filter fun v:ℕ=>(↑(3:ℕ):ℤ)^1∣(v:ℤ)-r.val
  let C:=range (3^(m+1-s))
  have L:(B ×ˢ C).card=3^m:=by
    unfold B C
    rw [card_product,Torus.Tree.residue_size (p:=3) (j:=1) P,card_range,←pow_add]
    congr 1;omega
  by_contra! R
  apply K.not_ge
  rw [←L]
  apply card_le_card_of_injOn (fun w:ℕ=>(w%3^s,w/3^(s+1)))
  · intro w W
    obtain ⟨T,Z⟩:=V w W
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩,?_⟩
    · have M:((w%3^s:ℕ):F)=w:=by
        rw [ZMod.natCast_eq_natCast_iff]
        exact (Nat.mod_modEq _ _).of_dvd (by exact dvd_pow_self _ P.ne')
      rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_natCast,ZMod.natCast_zmod_val,M,Z]
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by positivity),←pow_add,show m+1-s+(s+1)=m+2 by omega]
    exact T
  intro u U₁ v V₁ E
  obtain ⟨D,G⟩:=Prod.mk.inj E
  have H:(↑(3:ℕ):ℤ)^s∣(v:ℤ)-u:=by
    rw [←Nat.cast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff]
    exact D
  have Q:(↑(3:ℕ):ℤ)^(s+1)∣(v:ℤ)-u:=by
    by_contra N
    exact R u U₁ v V₁ ⟨H,N⟩
  rw [←Nat.cast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at Q
  exact (Nat.mod_add_div u (3^(s+1))).symm.trans (by
    rw [show u%3^(s+1)=v%3^(s+1) from Q,G,Nat.mod_add_div])
end Torus.Pencil.Arbor.Depth.Lens
