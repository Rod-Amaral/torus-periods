import TorusFiveArborLindenOne
namespace Torus.Pencil.Arbor.Depth.Linden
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
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
variable {M:F→F→ℕ} {a₁ a₂ b₁ b₂:F→F}
variable {ρ I₁ L₁ α₁:ZMod p} {φ:ℕ→ZMod p}
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
variable {r' h₀ h₁ h₂ k₀ k₁ k₂ g₀ g₁ g₂ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Tile
variable {L₁' T₁ T₂ T₃ : F}
open Torus.Pencil.Arbor.Depth.BranchRay.Mesh
open Torus.Pencil.Arbor.Depth.BranchRay.Rim
open Torus.Pencil.Arbor.Depth.BranchRay.Peak
open Torus.Pencil.Arbor.Depth.BranchRay.Summit
open Torus.Pencil.Arbor.Depth.BranchRay
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.Fibre
open Torus.Pencil.Arbor.Depth.Wave
open Torus.Pencil.Arbor.Depth.Orchard
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Shoal
open Torus.Pencil.Arbor.Depth.Pillar
variable {C₀ C₁ : F}
open Torus.Pencil.Arbor.Depth.Cypress

theorem boxes {I:Type} [Fintype I] [DecidableEq I]
    (H:ℕ) (g:I→ℕ→I)
    (S:I→Finset ℕ) (size:∀i,#(S i)=H)
    (low : ∀ i:I, ∀ x∈S i,
      2*(∑ l:I, ∑ y∈S l, if l≠i ∧ g l y=g i x then 1 else 0 : ℕ)<H) :
    ∀ i l:I, ∀ x∈S i, ∀ y∈S l, g l y=g i x → l=i := by
  let row (v i:I) := ((S i).filter (fun x => g i x=v)).card
  let total (v:I) := ∑ i,row v i
  have large {v i:I} (a : 0<row v i) :
      2*total v < H+2*row v i := by
    obtain ⟨x,hx⟩ := card_pos.mp a
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    have d := low i x hx
    rw [e] at d
    have er : ∑ l:I, ∑ y∈S l, (if l≠i ∧ g l y=v then 1 else 0:ℕ) =
        ∑ l∈univ.erase i,row v l := by
      rw [←add_sum_erase _ _ (mem_univ i)]
      simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte,sum_const_zero,zero_add]
      apply sum_congr rfl
      intro l hl
      simp [(mem_erase.mp hl).1,row]
    rw [er] at d
    unfold total
    rw [←add_sum_erase _ _ (mem_univ i)]
    omega
  have separate {v:I} (ge:H≤total v) {i l:I} (a:0<row v i) (b:0<row v l) : l=i := by
    by_contra ne
    have le : row v i+row v l≤total v := by
      unfold total
      rw [←add_sum_erase _ _ (mem_univ i)]
      exact Nat.add_le_add_left (single_le_sum (f:=row v)
        (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ _⟩)) _
    have := large a
    have := large b
    omega
  have lim (v:I) (_ : v∈univ) : total v≤H := by
    by_contra! no
    obtain ⟨i,hi,bi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i,row v i≠0 by
      change total v≠0;omega)
    unfold total at no
    rw [sum_eq_single_of_mem i hi (fun l _ ne => Nat.eq_zero_of_not_pos
      fun d => ne (separate no.le (Nat.pos_of_ne_zero bi) d))] at no
    exact no.not_ge (by simpa using (card_le_card (filter_subset (fun x => g i x=v) (S i))).trans (size i).le)
  have eq : ∑ v:I, total v=∑ _v:I, H := by
    unfold total row
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_card_fiberwise_eq_card_filter _ _ (g i)]
    simp [size]
  intro i l x hx y hy d
  apply separate (v:=g i x) ((sum_eq_sum_iff_of_le lim).mp eq _ (mem_univ _)).ge
  · exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,d⟩⟩


end Torus.Pencil.Arbor.Depth.Linden
