import TorusFiveRowGap
namespace Torus.RowGraph
open Finset Torus.Tree
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}


def mass (f : F→F) (y : F) := (univ.filter fun i => f i=y).card
def small (f : F→F) := (univ.image f).filter fun y => mass f y≤2
def big (f : F→F) := (univ.image f).filter fun y => ¬mass f y≤2

theorem pieces (f : F→F) : (small f).card + (big f).card = (univ.image f).card :=
  card_filter_add_card_filter_not _

theorem small_total (f : F→F) : ∑ j∈small f, mass f j = (regular f).card := by
  unfold mass
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext i
  simp [small,regular]
  rfl

theorem big_total (f : F→F) : (regular f).card + ∑ j∈big f, mass f j = p := by
  rw [←small_total, small, big,sum_filter_add_sum_filter_not]
  unfold mass
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ hi => mem_image_of_mem _ hi),
    card_univ,ZMod.card]

theorem Oblique.small_count (h : Oblique f) (odd : 2<p) :
    2*(small f).card ≤ (regular f).card + 1 := by
  have one : ((small f).filter fun i => mass f i=1).card≤1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨a,ma⟩ := mem_filter.mp hi
    obtain ⟨b,mb⟩ := mem_filter.mp hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_filter.mp a).1
    obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp b).1
    exact congrArg f (h.singleton (x := u) (y := v) odd ma mb)
  have bound : ∑ _i∈small f, 2 ≤ ∑ i∈small f, (mass f i+if mass f i=1 then 1 else 0) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    have pos : 0 < mass f (f u) := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    split <;> omega
  rw [sum_const,smul_eq_mul,sum_add_distrib,small_total,sum_boole,Nat.cast_id] at bound
  omega

#print axioms Oblique.small_count
end Torus.RowGraph
