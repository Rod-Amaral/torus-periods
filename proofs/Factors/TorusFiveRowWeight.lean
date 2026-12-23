import TorusPencilHeight
import TorusTangents
namespace Torus.RowGraph
open Finset Torus.Tree
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y s : ZMod p}

def Oblique (f : F → F) := ∀ i, Set.InjOn (slope f i) ↑(outside f i)

def rowSize (f : F → F) (x : F) := (Square.part f x).card
def defects (f : F → F) (x : F) := rowSize f x-2
def regular (f : F → F) := univ.filter (fun x => rowSize f x≤2)
def absent (f : F → F) (x : F) := univ \ (univ.erase x).image (slope f x)
def other (x y : F) := (univ.erase x).erase y
def weight (f : F → F) (x y : F) :=
  ∏ z ∈ other x y, (slope f x y-slope f x z)

private theorem scaled (a b : ZMod p) (ha : a ≠ 0) :
    ∏ m ∈ univ.erase (b/a), (b - m*a) = -1 := by
  have hn (m : ZMod p) (h : m ∈ univ.erase (b/a)) : b - m*a ≠ 0 := by
    intro hz
    exact (mem_erase.mp h).1 ((div_eq_iff ha).mpr (sub_eq_zero.mp hz)).symm
  have eq : ∏ m ∈ univ.erase (b/a), (b - m*a) = ∏ u : (ZMod p)ˣ, (u : ZMod p) := by
    refine prod_bij (fun m h => Units.mk0 _ (hn m h)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro m hm n hnn e
      have hh : b - m*a = b - n*a := congrArg Units.val e
      exact mul_right_cancel₀ ha (sub_right_injective hh)
    · intro u _
      have e : b - (b-u)/a*a = (u : ZMod p) := by rw [div_mul_cancel₀ _ ha, sub_sub_cancel]
      have h : (b-u)/a ∈ univ.erase (b/a) := by
        refine mem_erase.mpr ⟨?_,mem_univ _⟩
        intro he
        rw [he, div_mul_cancel₀ _ ha, sub_self] at e
        exact u.ne_zero e.symm
      exact ⟨_,h, Units.ext e⟩
  rw [eq,← Units.coe_prod (fun u : (ZMod p)ˣ => u),FiniteField.prod_univ_units_id_eq_neg_one]
  simp


theorem field_product (s : F) : ∏ z ∈ univ.erase s, (s-z) = -1 := by
  simpa using scaled 1 s one_ne_zero

theorem symmetry (f : F → F) (x y : F) : slope f y x=slope f x y := by
  simp only [slope]
  rw [←neg_sub (f y),←neg_sub y,neg_div_neg_eq]

theorem line_eq (f : F → F) (ne : x≠y) : slope f x y * (y-x) = f y-f x :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)

theorem weight_flip (f : F → F) (ne : x≠y) : weight f y x= -weight f x y := by
  let a : F := ∏ z ∈ other x y, (x-z)
  let b : F := ∏ z ∈ other x y, (y-z)
  have A : a*(x-y)= -1 := by
    exact (prod_erase_mul (univ.erase x) (fun z => x-z)
      (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)).trans (field_product _)
  have o : other x y=other y x := by ext z; simp [other,and_comm]
  have B : b*(y-x)= -1 := by
    unfold b
    rw [o]
    exact (prod_erase_mul (univ.erase y) (fun z => y-z)
      (mem_erase.mpr ⟨ne,mem_univ _⟩)).trans (field_product _)
  have ab : b= -a := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne.symm)
    rw [B,neg_mul,←mul_neg,neg_sub,A]
  have an : a≠0 := by intro v;rw [v,zero_mul] at A;exact zero_ne_one (neg_eq_zero.mp A.symm).symm
  have E : weight f y x*b=weight f x y*a := by
    unfold weight
    rw [←o,symmetry f x y]
    dsimp [a,b]
    rw [←prod_mul_distrib,←prod_mul_distrib]
    apply prod_congr rfl
    intro z hz
    obtain ⟨zy,hz⟩ := mem_erase.mp hz
    have zx := (mem_erase.mp hz).1
    linear_combination line_eq f ne + line_eq f zy.symm - line_eq f zx.symm
  rw [ab,mul_neg] at E
  apply mul_right_cancel₀ an
  rw [neg_mul,←E,neg_neg]

#print axioms weight_flip
end Torus.RowGraph
