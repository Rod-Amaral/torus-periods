import TorusFiveWeaveGood
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {i j k l : ZMod p}

theorem DistinctRows.empty (ha:0<a) (D : DistinctRows p (a+1) (child z i))
    (h : Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (kj:k≠j) (same : root p (child z i) k=root p (child z i) j) :
    longLoad p (a+3) 2 z (put i (put j 0))=0 := by
  unfold longLoad
  rw [sum_digits]
  apply sum_eq_zero
  intro l _
  rw [sum_digits]
  apply sum_eq_zero
  intro t _
  apply sum_eq_zero
  intro y hy
  have b := mem_range.mp hy
  unfold longWeight
  apply sum_eq_zero
  intro d hd
  apply ite_eq_right
  rintro ⟨ex,dv⟩
  have e := Int.modEq_iff_dvd.mpr dv
  by_cases li:l=i
  · subst l
    rw [dx] at ex
    have d1 : d=1 := by
      have lt := mem_range.mp hd
      by_contra v
      have eq : d=0 := by omega
      apply ex.2
      rw [eq,show 0+1=1 by decide,pow_one]
      exact dvd_mul_right _ _
    subst d
    have tj : t≠j := by
      intro a
      subst t
      apply ex.2
      rw [dx,sq,←mul_assoc]
      exact dvd_mul_right _ _
    exact D.within ha h tj b e
  apply D.away ha h kj same li (put_lt t b)
  exact e.of_dvd (pow_dvd_pow _ (by omega))

theorem DistinctRows.cost (ha:0<a) (D : DistinctRows p (a+1) (child z i))
    (h : Feasible p (a+3) n z) (odd:2<p) :
    heightIndex p (a+1)+5≤n := by
  by_contra! no
  have g := h.raise_height (b:=heightIndex p (a+1)+4) (by omega)
  obtain ⟨u,v,ne,e⟩ := (g.restrict i).duplicate odd
  have anch := D.anchor ha g odd ne e
  have b := g.all_cuts odd anch (b:=2) (by decide) (by omega)
  rw [D.empty ha g ne e] at b
  exact (Nat.pow_pos (prime p).pos).not_ge b

#print axioms DistinctRows.cost
end Torus.Pencil
