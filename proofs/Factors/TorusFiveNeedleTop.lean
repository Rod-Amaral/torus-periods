import TorusFiveNeedleZero

/-! A set of p+2 affine points with only horizontal triples. -/
namespace Torus.Needle
open Finset Polynomial Torus.Tree
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
open Torus.Pencil (h factors cut homogeneous wr wr_sum integrate)
variable {x y : ι → ZMod p}


theorem top (F H : (ZMod p)[X]) (deg : F.natDegree = p+2)
    (low : H.natDegree ≤ p+1) (eq : wr F H = F)
    (high : 3≤H.natDegree) : False := by
  have nf : F ≠ 0 := by intro hf; rw [hf,natDegree_zero] at deg;omega
  have nh : H ≠ 0 := by intro hh; rw [hh,natDegree_zero] at high;omega
  have z := congrArg (fun Q : (ZMod p)[X] => Q.coeff (F.natDegree+(H.natDegree-1))) eq
  dsimp only [wr] at z
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (show F.natDegree<F.natDegree+(H.natDegree-1) by omega),
    coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_derivative_le H),
    show F.natDegree+(H.natDegree-1)=F.natDegree-1+H.natDegree by omega,
    coeff_mul_add_eq_of_natDegree_le (natDegree_derivative_le F) le_rfl,coeff_derivative,
    coeff_derivative,←Nat.cast_add_one,←Nat.cast_add_one,
    Nat.sub_one_add_one (show H.natDegree≠0 by omega),Nat.sub_one_add_one (show F.natDegree≠0 by omega),
    coeff_natDegree,coeff_natDegree] at z
  have l : H.leadingCoeff*F.leadingCoeff*((↑H.natDegree:ZMod p)-F.natDegree)=0 := by
    linear_combination z
  have same := (mul_eq_zero.mp l).resolve_left (mul_ne_zero
    (leadingCoeff_ne_zero.mpr nh) (leadingCoeff_ne_zero.mpr nf))
  have ee : (↑(F.natDegree-H.natDegree):ZMod p)=0 := by
    rw [Nat.cast_sub (show H.natDegree≤F.natDegree by omega),←sub_eq_zero.mp same,sub_self]
  have := Nat.le_of_dvd (show 0<F.natDegree-H.natDegree by omega)
    ((ZMod.natCast_eq_zero_iff _ _).mp ee)
  omega

#print axioms top
end
end Torus.Needle
