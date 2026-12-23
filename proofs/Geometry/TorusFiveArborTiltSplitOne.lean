import TorusFiveArborTiltDefect
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy
variable [Fact p.Prime]
local notation "F" => ZMod p

noncomputable def mat (p:ℕ) [Fact p.Prime] (f:ι→Point) (V:Finset ι) (y x:ZMod p):ℕ:=
    ((row f V y).filter fun i=>((f i).1:ZMod p)=x).card

theorem mat_mass (p:ℕ) [Fact p.Prime] (f:ι→Point) (V:Finset ι):
    mass (mat p f V)=V.card:=by
  rw [←rows_sum (p:=p) f V]
  unfold mass
  apply sum_congr rfl
  intro y _
  unfold mat
  rw [sum_card_fiberwise_eq_card_filter _ univ (fun i=>((f i).1:ZMod p))]
  simp

theorem entry (t c:ℤ) (y:F):
    (pick p (fun v=>t*v+c) f (row f V y)).card=mat p f V y (t*y+c):=by
  unfold pick mat
  congr 1
  apply filter_congr
  intro i hi
  simp only [←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_mul,(mem_filter.mp hi).2]

theorem splitOne (A:Abundant p k d f V) (small:d*d<p):
    ∃v:F→ℕ,(∑y,v y)=k ∧ ∀y,Bound p (v y) f (row f V y):=by
  have H (t c:F):scan (mat p f V) t c≤k:=by
    have B:=A.1 t.val c.val
    rw [←rows_sum (p:=p) f] at B
    simp only [row_pick,entry,Int.cast_natCast,ZMod.natCast_zmod_val] at B
    exact B
  have J:=bound_sum (Fact.out (p:=p.Prime)).pos A.1
  have B:=A.2
  obtain ⟨v,U,X⟩:=line_total (d:=p*k-V.card) _ H (by rw [mat_mass];omega)
    ((Nat.mul_self_le_mul_self (show p*k-V.card≤d by omega)).trans_lt small)
  refine ⟨v,U,fun y t c=>?_⟩
  rw [entry]
  exact X _ _

#print axioms splitOne

end Energy

end Torus.Projection
