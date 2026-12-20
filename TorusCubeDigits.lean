import TorusCubeDesign

/-! Pair each nonzero low digit i with -i, using disjoint third digits. -/
namespace Torus.Cube
open Finset
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

def left (i : F) : Prop := i.val ≤ (-i).val
instance (i : F) : Decidable (left i) := by unfold left; infer_instance

def sign (i : F) : F := if left i then 1 else -1
def gap (i : F) : F := if -i = i then 1 else -i-i

theorem sign_ne (i : F) : sign i ≠ 0 := by unfold sign; split <;> simp
theorem gap_ne (i : F) : gap i ≠ 0 := by
  unfold gap; split
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (by assumption)

namespace Design
variable (D : Design p) {i j x y z : ZMod p}

def G (i x : F) := if left i then D.A x else D.c - D.A x
def J (i x : F) := sign i * D.B x / gap i

theorem g_diff (i x y : F) : D.G i y - D.G i x = sign i * (D.A y-D.A x) := by
  unfold G sign; split <;> ring

theorem j_diff (i x y : F) :
    D.J i y - D.J i x = sign i * (D.B y-D.B x)/gap i := by
  unfold J; ring

theorem opp (h : i ≠ j) (eq : i^2 = j^2) : j = -i :=
  neg_eq_iff_eq_neg.mp ((sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_left h).symm

theorem g_cross (h : i ≠ j) (eq : i^2 = j^2) (x y : F) :
    D.G j y - D.G i x = sign i * (D.c - D.A x - D.A y) := by
  have he := opp h eq
  subst j
  have hn : i.val ≠ (-i).val := fun e => h (ZMod.val_injective p e)
  unfold G sign
  rcases lt_or_gt_of_ne hn with hl|hr
  · have a : ¬left (-i) := by unfold left; rw [neg_neg]; exact hl.not_ge
    have b : left i := hl.le
    rw [ite_eq_right a,ite_eq_left b,ite_eq_left b]; ring
  · have a : left (-i) := by unfold left; rw [neg_neg]; exact hr.le
    have b : ¬left i := hr.not_ge
    rw [ite_eq_left a,ite_eq_right b,ite_eq_right b]; ring

theorem g_sep (h : i ≠ j) (eq : i^2 = j^2) (x y : F) : D.G j y - D.G i x ≠ 0 := by
  rw [D.g_cross h eq]
  exact mul_ne_zero (sign_ne _) (D.sep _ _)

theorem g_equal (eq : D.G i x = D.G i y) : D.A x = D.A y := by
  have h := D.g_diff i y x
  rw [eq,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (sign_ne i))

theorem j_sep (h : x ≠ y) (eq : D.G i x = D.G i y) : D.J i y - D.J i x ≠ 0 := by
  rw [D.j_diff]
  exact div_ne_zero (mul_ne_zero (sign_ne _) (D.separate h (D.g_equal eq))) (gap_ne _)

theorem j_cross (h : i ≠ j) (eq : i^2 = j^2) (xy : x ≠ y) (ge : D.G i x = D.G i y)
    (z : F) : (y-x)*(D.G j z-D.G i x) ≠ (D.J i y-D.J i x)*(j-i) := by
  have gap_eq : gap i = j-i := by
    rw [opp h eq]
    unfold gap
    exact ite_eq_right (by rw [← opp h eq]; exact h.symm)
  rw [D.g_cross h eq,D.j_diff,gap_eq,div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm)]
  intro E
  apply D.avoid xy (D.g_equal ge) z
  apply mul_left_cancel₀ (sign_ne i)
  linear_combination -E

theorem g_flat (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (h : (y-x)*(D.G i z-D.G i x) = (D.G i y-D.G i x)*(z-x)) :
    D.G i x = D.G i y ∧ D.G i x = D.G i z := by
  rw [D.g_diff,D.g_diff] at h
  have h' : (y-x)*(D.A z-D.A x) = (z-x)*(D.A y-D.A x) := by
    apply mul_left_cancel₀ (sign_ne i)
    linear_combination h
  obtain ⟨a,b⟩ := D.flat_first xy xz yz h'
  simp only [G,← a,← b,and_self]

theorem j_flat (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (h : D.G i x = D.G i y) (k : D.G i x = D.G i z) :
    (y-x)*(D.J i z-D.J i x) ≠ (D.J i y-D.J i x)*(z-x) := by
  rw [D.j_diff,D.j_diff]
  intro eq
  apply (D.half _).2 x y z rfl (D.g_equal h).symm (D.g_equal k).symm xy xz yz
  apply mul_left_cancel₀ (div_ne_zero (sign_ne i) (gap_ne i))
  linear_combination eq

end Design
end Torus.Cube
