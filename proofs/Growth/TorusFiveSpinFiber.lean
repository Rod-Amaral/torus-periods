import TorusFiveSpinFlip
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

def slope (D:Curve p) (y t:F) := -jac D y t

theorem fiber (D:Curve p) (y b:F) (V:Finset F) :
    (V.filter (fun t=>slope D y t=b)).card≤2 := by
  by_cases ne:(V.filter (fun t=>slope D y t=b)).Nonempty
  · obtain ⟨v,hv⟩:=ne
    let l:=2*(1-D.a)*y-D.b
    have sub:V.filter (fun t=>slope D y t=b) ⊆ {v,2*y-v+l/D.a}:=by
      intro w hw
      have e:=((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm)
      unfold slope jac at e
      have z:(w-v)*(w-(2*y-v+l/D.a))=0:=by
        have h:=D.bend
        unfold l
        field_simp
        apply mul_left_cancel₀ h
        rw [mul_zero]
        linear_combination -e
      exact mem_insert.mpr ((mul_eq_zero.mp z).imp sub_eq_zero.mp
        (fun s=>mem_singleton.mpr (sub_eq_zero.mp s)))
    exact (card_le_card sub).trans card_le_two
  simp [not_nonempty_iff_eq_empty.mp ne]

theorem coverage (D:Curve p) (y:F) (V:Finset F) : V.card≤(V.image (slope D y)).card*2 := by
  have t:=sum_le_sum (s:=V.image (slope D y)) (fun b _=>fiber D y b V)
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun a h=>mem_image_of_mem _ h),
    sum_const,smul_eq_mul] at t
  exact t

#print axioms coverage
end
end Torus.Mirror.Spin
