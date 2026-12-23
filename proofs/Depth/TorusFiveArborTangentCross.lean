import TorusFiveArborTangentRays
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

def sameAt (a₁ r₁:F→F) (h i l:F) : Prop :=
  i≠h ∧ l≠h ∧ rayAt a₁ r₁ h i=rayAt a₁ r₁ h l

noncomputable def contacts (a₁ r₁:F→F) (h i:F) : ℕ :=
  ∑l ∈ univ.erase i, if sameAt a₁ r₁ h i l then 1 else 0

theorem contacts_eq (D:i≠h) :
    contacts a₁ r₁ h i = (through a₁ r₁ h (rayAt a₁ r₁ h i)).card-1:=by
  rw [←card_erase_of_mem (show i∈through a₁ r₁ h (rayAt a₁ r₁ h i) from
    mem_filter.mpr ⟨mem_erase.mpr ⟨D,mem_univ _⟩,rfl⟩)]
  unfold contacts
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  congr 1
  ext l
  simp [through,sameAt,D,eq_comm]

theorem low (E:∀i:F,Private S i (a₁ i) (r₁ i)) (h:F):
    2*(S h).card ≤ (∑i:F, contacts a₁ r₁ h i)+2:=by
  let T:=univ \ S h
  have U:2*(∑A∈T,(through a₁ r₁ h A).card) ≤
      (∑i ∈ univ.erase h,contacts a₁ r₁ h i) + 2*T.card:=by
    have M:∀i∈univ.erase h,rayAt a₁ r₁ h i∈T:=
      fun i I=>mem_sdiff.mpr ⟨mem_univ _,(E i).2.2 h (mem_erase.mp I).1.symm⟩
    rw [←sum_fiberwise_of_maps_to M,show 2*T.card=∑_A∈T,2 by simp [mul_comm],
      ←sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro A _
    change 2*(through a₁ r₁ h A).card≤(∑i∈through a₁ r₁ h A,contacts a₁ r₁ h i)+2
    have V: (∑i∈through a₁ r₁ h A,contacts a₁ r₁ h i) =
        (through a₁ r₁ h A).card*((through a₁ r₁ h A).card-1):=by
      conv_rhs => rw [←smul_eq_mul,←sum_const]
      apply sum_congr rfl
      intro i I
      obtain ⟨N,L⟩:=mem_filter.mp I
      rw [contacts_eq (mem_erase.mp N).1,L]
    rw [V]
    generalize (through a₁ r₁ h A).card = b
    by_cases J:b≤1
    · omega
    nlinarith [Nat.sub_add_cancel (by omega:1≤b)]
  have C:T.card+(S h).card=p:=by
    simpa [T,ZMod.card] using card_sdiff_add_card_eq_card (subset_univ (S h))
  have D:=sum_le_sum_of_subset (f:=contacts a₁ r₁ h) (subset_univ (univ.erase h))
  unfold T at U C
  rw [rowCount E] at U
  omega

end Torus.Pencil.Arbor.Depth.Tangent
