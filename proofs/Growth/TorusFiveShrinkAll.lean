import TorusFiveShrinkLips
namespace Torus.Pencil.Ternary
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
open Torus.Pencil.Trio.Deeper
variable {u v w:ℕ→ℤ} {m:ℕ}


def transversal (a:ℕ) :=
  ∃w:ℕ→ℤ,columns (3^(a+4)) (3^(a+8)) w ∧ localRule a w

theorem shrink (h:Feasible 3 (a+4) (2*(a+4)+1) z) : transversal a:=by
  have E:=last_four h
  rw [Nat.add_sub_cancel] at E
  let w:=fun x=> (z x-z 0)/(3:ℤ)^a
  have f:∀x<3^(a+4),z x=z 0+(3:ℤ)^a*w x:=by
    intro x hx
    dsimp only [w]
    rw [show (3:ℤ)=↑(3:ℕ) from rfl, Int.mul_ediv_cancel' (E 0 (Nat.pow_pos (prime 3).pos) x hx)]
    ring
  refine ⟨w,(compression (n:=a+8) f).mp ?_,rule_of_lip h.lip f⟩
  rw [show a+1+(a+8)=2*(a+4)+1 by omega]
  exact h.free

theorem index_iff :
    heightIndex 3 (a+4)=2*(a+4)+1 ↔ transversal a:=by
  have F:=feasible_iff (p:=3) (a:=a+4) (b:=2*(a+4)+1) (by omega) (by omega)
  constructor
  · intro e
    obtain ⟨z,h⟩:=F.mpr e.le
    exact shrink h
  rintro ⟨w,v,h⟩
  exact le_antisymm (F.mp ⟨_,h.expand v⟩) (odd_index (by omega) (by decide))

theorem least_iff :
    IsLeast {M|SetPeriod (3^(a+4)) M} (3^(2*(a+4)+1)) ↔ transversal a:=by
  have L:=(all_widths (3^(a+4)) (one_lt_pow₀ (by decide) (by omega))).1
  rw [power_index (prime 3) (by omega)] at L
  rw [←index_iff]
  constructor
  · intro u
    exact (pow_right_strictMono₀ (by decide:(1:ℕ)<3)).injective (L.unique u)
  intro e
  rw [←e]
  exact L

theorem fixed_ratio :
    IsLeast {M|SetPeriod (3^(a+4)) M} (3*(3^(a+4))^2) ↔
      ∃w:ℕ→ℤ,columns (3^(a+4)) (81*3^(a+4)) w ∧ localRule a w:=by
  rw [show 3*(3^(a+4))^2=3^(2*(a+4)+1) by rw [←pow_mul,mul_comm (a+4) 2,pow_succ'],
     show 81*3^(a+4)=3^(a+8) by rw [show a+8=4+(a+4) by omega,pow_add 3 4 (a+4)]; rfl]
  exact least_iff

#print axioms index_iff
#print axioms least_iff
#print axioms fixed_ratio

end Torus.Pencil.Ternary
