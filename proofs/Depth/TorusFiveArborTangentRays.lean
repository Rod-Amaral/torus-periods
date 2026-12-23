import TorusFiveArborSliceBoundLevels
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

def Private (S : F → Finset F) (i A ρ:F): Prop :=
  ρ≠0 ∧ A∈S i ∧ ∀j:F, j≠i → A+ρ*(j-i)∉S j

noncomputable def rays (S : F → Finset F) (i A:F) : Finset F :=
  univ.filter (Private S i A)

theorem mem_rays : ρ ∈ rays S i A ↔ Private S i A ρ := by simp [rays]

theorem Private.apart (H:Private S i A ρ) (K:Private S l B σ)
    (N:i≠l) (D:A+ρ*(h-i)=B+σ*(h-l)) : ρ ≠ σ:=by
  rintro rfl
  apply H.2.2 l N.symm
  have E:A+ρ*(l-i)=B:=by linear_combination D
  rw [E]
  exact K.2.1

theorem Private.unique (H:Private S i A ρ) (K:Private S l B σ)
    (N:i≠l) (D:A+ρ*(h-i)=B+σ*(h-l)) {j:ZMod p}
    (E:A+ρ*(j-i)=B+σ*(j-l)) : h=j:=by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (H.apart K N D))
  linear_combination D-E

theorem Private.limit (N:l≠i) (S : F → Finset F) (A:F) :
    (rays S i A).card+(S l).card≤p:=by
  let T:=univ \ S l
  have D:T.card+(S l).card=p:=by
    simpa [T,ZMod.card] using card_sdiff_add_card_eq_card (subset_univ (S l))
  have U:(rays S i A).card≤T.card:=by
    apply card_le_card_of_injOn (fun r:F=>A+r*(l-i))
    · exact fun _ R=>mem_sdiff.mpr ⟨mem_univ _,(mem_rays.mp R).2.2 l N⟩
    exact fun _ _ _ _ E=>mul_right_cancel₀ (sub_ne_zero.mpr N) (add_left_cancel E)
  omega

variable {a₁ r₁ : ZMod p → ZMod p}

def rayAt (a₁ r₁ : F → F) (h i:F):F:=a₁ i+r₁ i*(h-i)

def through (a₁ r₁ : F → F) (h A:F) : Finset F :=
  (univ.erase h).filter (fun i=>rayAt a₁ r₁ h i=A)

theorem rowCount (E:∀i:F,Private S i (a₁ i) (r₁ i)) (h:F):
    ∑ A ∈ univ \ S h, (through a₁ r₁ h A).card = p-1:=by
  unfold through
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  · simp [card_erase_of_mem,ZMod.card]
  exact fun i I=>mem_sdiff.mpr ⟨mem_univ _,(E i).2.2 h (mem_erase.mp I).1.symm⟩

end Torus.Pencil.Arbor.Depth.Tangent
