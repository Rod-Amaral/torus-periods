import TorusFiveTwinLink
import TorusCubeField
namespace Torus.Mirror
open Finset
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {A B : ZMod q → ZMod q}

def apart (A B : Q → Q) :=
  ∀ i j x:Q, A i*(x-i)^2+B i*(x-i) = A j*(x-j)^2+B j*(x-j) → i=j

theorem apart.tangent (h : apart A B) {i : Q} (nz : A i≠0) : B i=0 := by
  let j := i-B i/A i
  have e : (j-i)*A i= -B i := by
    simp [j,neg_mul,div_mul_cancel₀ _ nz]
  have same : i=j := h i j j (by linear_combination (j-i)*e)
  rw [←same,sub_self,zero_mul] at e
  exact neg_eq_zero.mp e.symm

theorem apart.nonsquare (h : apart A B) (big : 7≤q) {i j : Q}
    (hi : A i≠0) (hj : A j≠0) (ne : i≠j) : ¬IsSquare (A i/A j) := by
  rintro ⟨t,ht⟩
  have eq := (div_eq_iff hj).mp ht
  obtain ⟨s,hs,d⟩ : ∃ s:Q, s≠1 ∧ A i=s*s*A j := by
    by_cases v : t=1
    · refine ⟨-1,fun e => Cube.two big ?_,by simpa [v] using eq⟩
      linear_combination -e
    exact ⟨t,v,eq⟩
  let x := (s*i-j)/(s-1)
  have f : s*(x-i)=x-j := by
    have e : x*(s-1)=s*i-j := div_mul_cancel₀ _ (sub_ne_zero.mpr hs)
    linear_combination e
  apply ne
  apply h i j x
  rw [h.tangent hi,h.tangent hj,d,←f]
  ring

theorem apart.few (h : apart A B) (big : 7≤q) :
    (univ.filter fun i => A i≠0).card≤2 := by
  by_contra! no
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp no
  simp only [mem_filter,mem_univ,true_and] at hi hj hk
  have s := Cube.ns_mul big (h.nonsquare big hi hj ij) (h.nonsquare big hj hk jk)
  rw [div_mul_div_cancel₀ hj] at s
  exact h.nonsquare big hi hk ik s

#print axioms apart.few
end Torus.Mirror
