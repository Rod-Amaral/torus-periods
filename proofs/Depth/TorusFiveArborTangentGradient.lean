import TorusFiveArborEnergyTight
namespace Torus.Chain.Canopy.Tangent
open Finset
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}

def slope (f : F → F) (x y : F) : F := (f y-f x)/(y-x)
def gradient (U : Finset F) (f : F → F) (x : F) : F :=
  ∑ y ∈ U.erase x, slope f x y

theorem flip (f : F → F) (x y : F) : slope f x y = slope f y x := by
  rw [slope,slope,←neg_sub (f x),←neg_sub x,neg_div_neg_eq]

theorem reduce {u : F} (N : x ≠ u) (M : y ≠ u) (L : y ≠ x) :
    slope f x y - slope f u y = (x-u)*slope (slope f u) x y := by
  unfold slope
  have B := sub_ne_zero.mpr N
  have C := sub_ne_zero.mpr M
  have D := sub_ne_zero.mpr L
  field_simp
  ring

theorem gradient_sub {u : F} (X : x ∈ U) (I : u ∈ U) (L : x ≠ u) :
    gradient U f x - gradient U f u =
      (x-u) * gradient (U.erase u) (slope f u) x := by
  rw [gradient,gradient,←sum_erase_add _ _ (mem_erase.mpr ⟨L.symm,I⟩),
    ←sum_erase_add _ (slope f u) (mem_erase.mpr ⟨L,X⟩),
    flip f x u,add_sub_add_right_eq_sub,erase_right_comm,←sum_sub_distrib,
    gradient,mul_sum]
  apply sum_congr rfl
  intro y Y
  exact reduce L (mem_erase.mp (mem_erase.mp Y).2).1 (mem_erase.mp Y).1

theorem constant_zero (H : ∀ x ∈ U, gradient U f x = 0) :
    ∀ x ∈ U, ∀ y ∈ U, f y = f x := by
  induction U using Finset.strongInductionOn generalizing f with
  | _ U ih =>
    intro x X y Y
    by_cases E : y=x
    · rw [E]
    have K : ∀ u ∈ U.erase x, gradient (U.erase x) (slope f x) u = 0 := by
      intro u A
      obtain ⟨N,B⟩ := mem_erase.mp A
      have W := gradient_sub (f:=f) B X N
      rw [H _ B,H _ X,sub_self] at W
      exact (mul_eq_zero.mp W.symm).resolve_left (sub_ne_zero.mpr N)
    have W := ih (U.erase x) (erase_ssubset X) K y (mem_erase.mpr ⟨E,Y⟩)
    have B := H x X
    rw [gradient,sum_congr rfl W,sum_const,nsmul_eq_mul] at B
    have L : (U.erase x).card < p := by
      have D := card_le_univ U
      rw [ZMod.card] at D
      exact (card_lt_card (erase_ssubset X)).trans_le D
    have A : 0 < (U.erase x).card := card_pos.mpr ⟨y,mem_erase.mpr ⟨E,Y⟩⟩
    have N : ((U.erase x).card : F) ≠ 0 := by
      intro Q
      have V := congrArg ZMod.val Q
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt L,ZMod.val_zero] at V
      exact A.ne' V
    have V := (mul_eq_zero.mp B).resolve_left N
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp V).resolve_right (sub_ne_zero.mpr E))

theorem equal_sums (H : ∀ x ∈ U, ∀ y ∈ U, gradient U f x = gradient U f y)
    (I : i ∈ U) (X : x ∈ U) (Y : y ∈ U) (A : x ≠ i) (B : y ≠ i) :
    slope f i y = slope f i x := by
  have K : ∀ u ∈ U.erase i, gradient (U.erase i) (slope f i) u = 0 := by
    intro u L
    obtain ⟨N,V⟩ := mem_erase.mp L
    have W := gradient_sub (f:=f) V I N
    rw [H _ V _ I,sub_self] at W
    exact (mul_eq_zero.mp W.symm).resolve_left (sub_ne_zero.mpr N)
  exact constant_zero K x (mem_erase.mpr ⟨A,X⟩) y (mem_erase.mpr ⟨B,Y⟩)

#print axioms equal_sums
end Torus.Chain.Canopy.Tangent
