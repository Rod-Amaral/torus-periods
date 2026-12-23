import TorusFiveMirrorNoPoles
namespace Torus.Mirror
open Finset Torus.Tree Torus.RowGraph
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {f : ZMod p → ZMod p} {x y : ZMod p}
variable {a b c d e : ZMod p}

theorem quad_affine (big : 3<p)
    (inj : ∀ i j:F, i≠0 → j≠0 → a+b*i+c*i^2=a+b*j+c*j^2 → i=j) : c=0 := by
  by_contra cn
  have large : 2<(univ.erase (0:F)).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    omega
  have eq (i:F) (hi : i∈univ.erase 0) : (2*c^2)*i^2+(3*b*c)*i+b^2=0 := by
    let j := -(b+c*i)/c
    have e : j*c= -(b+c*i) := div_mul_cancel₀ _ cn
    have b : (b+c*i)*(b+2*c*i)=0 := by
      by_cases z : j=0
      · apply mul_eq_zero_of_left
        rw [z,zero_mul] at e
        exact neg_eq_zero.mp e.symm
      have ij := inj i j (mem_erase.mp hi).1 z (by linear_combination (i-j)*e)
      apply mul_eq_zero_of_right
      linear_combination e+c*ij
    convert b using 1
    ring
  have k := (Paired.eq_quad large eq).1
  exact (mul_ne_zero (RowGraph.two_ne (by omega)) (pow_ne_zero 2 cn)) k

theorem Both.affine (h : Both f) (big : 5<p)
    (inj : ∀ i j:F, i≠0 → j≠0 → f i=f j → i=j) :
    ∃ a b : F, ∀ t:F, t≠0 → f t=a+b*t := by
  obtain ⟨a,b,c,eq⟩ := h.quadratic big
  have z : c=0 := quad_affine (a:=a) (b:=b) (by omega)
    (fun i j hi hj e => inj i j hi hj (by rw [eq i hi,eq j hj,e]))
  exact ⟨a,b,fun t ht => by simpa [z] using eq t ht⟩

#print axioms Both.affine
end Torus.Mirror
