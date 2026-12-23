import TorusFiveArborAheadExamples
namespace Torus.Near
open Finset ArcGap Tall Ovals
open scoped Classical
variable {m n p q a b k t u v d N r s : ℕ} {I J : Type}

def debt (t d u:ℕ) := d-(t-u)

theorem choose_weight (hm:0<m) (le:u≤t) (w:Fin t→ℕ)
    (many:m*t≤(∑ x,w x)+d) :
    ∃A:Finset (Fin t), A.card=u ∧ m*u≤(∑ x∈A,w x)+debt t d u := by
  let G:=univ.filter fun x=>m≤w x
  by_cases H:u≤G.card
  · obtain ⟨A,U,E⟩:=exists_subset_card_eq H
    refine ⟨A,E,?_⟩
    have B:=sum_le_sum (s:=A) (f:=fun _=>m) (g:=w) (fun x X=>(mem_filter.mp (U X)).2)
    rw [sum_const,E,smul_eq_mul,Nat.mul_comm] at B
    omega
  have K:t-u≤(univ \ G).card:=by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin];omega
  obtain ⟨B,U,E⟩:=exists_subset_card_eq K
  refine ⟨univ \ B,by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,E];omega,?_⟩
  have R:=sum_le_card_nsmul B w (m-1) (by
    intro x X
    have Y:¬m≤w x:=fun h=>(mem_sdiff.mp (U X)).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega)
  rw [E,smul_eq_mul,Nat.mul_sub,mul_one,Nat.sub_mul] at R
  have Y:=Nat.mul_le_mul_right (t-u) (show 1≤m from hm)
  rw [one_mul,mul_comm m,Nat.sub_mul] at Y
  have Z:=sum_sdiff (subset_univ B) (f:=w)
  rw [Nat.mul_comm m t] at many
  rw [Nat.mul_comm m u]
  have T:=Nat.mul_le_mul_right m le
  have D: (∑ x∈B,w x)+(t-u)+u*m ≤ t*m :=by
    have H₁:=Nat.add_le_of_le_sub Y R
    exact Nat.add_le_of_le_sub T H₁
  unfold debt
  omega
end Torus.Near
