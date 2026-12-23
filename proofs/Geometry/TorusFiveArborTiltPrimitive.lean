import TorusFiveArborTiltResidue
namespace Torus.Pencil.Rows
open Finset Polynomial Torus.Tree
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

theorem tooMany (F H : (ZMod p)[X]) (deg : F.natDegree ≤ p+2)
    (low:H.natDegree<F.natDegree) (eq : wr F H = F)
    (S:Finset (ZMod p)) (large:3≤S.card) (roots:∀x∈S,eval x H=0):False:=by
  have nf:F≠0:=by rintro rfl;rw [natDegree_zero] at low;omega
  have nh:H≠0:=by
    intro w
    rw [w,wr,map_zero,mul_zero,mul_zero,sub_zero] at eq
    exact nf eq.symm
  have hi:3≤H.natDegree:=by
    by_contra! h
    apply nh
    exact H.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f:=fun i:↥S=>i.val)
      Subtype.val_injective (fun i=>roots i i.2) (by rw [Fintype.card_coe];omega)
  have D: (F.natDegree:ZMod p)≠(H.natDegree:ZMod p):=by
    intro v
    have e:((F.natDegree-H.natDegree:ℕ):ZMod p)=0:=by rw [Nat.cast_sub low.le,v,sub_self]
    have X:=Nat.le_of_dvd (by omega:0<F.natDegree-H.natDegree)
      ((ZMod.natCast_eq_zero_iff _ _).mp e)
    omega
  have L:=congrArg (fun Q:(ZMod p)[X]=>Q.coeff (F.natDegree+(H.natDegree-1))) eq
  dsimp only [wr] at L
  have C: F.natDegree+(H.natDegree-1)=(F.natDegree-1)+H.natDegree:=by omega
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (by omega:F.natDegree<F.natDegree+(H.natDegree-1)),
    coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_derivative_le H),C,
    coeff_mul_add_eq_of_natDegree_le (natDegree_derivative_le F) le_rfl,
    coeff_derivative,coeff_derivative,←Nat.cast_add_one,←Nat.cast_add_one,
    Nat.sub_one_add_one (by omega),Nat.sub_one_add_one (by omega),
    coeff_natDegree,coeff_natDegree] at L
  apply mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr nf) (leadingCoeff_ne_zero.mpr nh))
    (sub_ne_zero.mpr D)
  linear_combination -L

theorem assemble {f : ι → ZMod p} (size:Fintype.card ι=p+2)
    (large:3≤(univ.image f).card)
    (H K : ZMod p → (ZMod p)[X]) (given : ∀ y ∈ univ.image f, Piece f y (H y) (K y)) :
    False := by
  let S := univ.image f
  let G := ∑ y ∈ S, K y
  have div : whole f ∣ G - 1 := by
    rw [← all_blocks]
    apply prod_dvd_of_coprime (fun _ _ _ _ ne => coprime f ne)
    intro x hx
    unfold G
    rw [← sum_erase_add S K hx,add_sub_assoc]
    exact dvd_add (dvd_sum (fun y hy => (given y (mem_erase.mp hy).2).vanish x
      (mem_erase.mp hy).1.symm)) (given x hx).match_y
  have ub : G.natDegree ≤ Fintype.card ι-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun y hy => (given y hy).degK)
  have hp := (prime p).two_le
  have one : G = 1 := by
    by_contra hn
    have le := natDegree_le_of_dvd div (sub_ne_zero.mpr hn)
    rw [deg_whole] at le
    have h := le.trans (natDegree_sub_le G 1)
    rw [natDegree_one] at h
    omega
  let Q := ∑ y ∈ S, H y
  have lq : Q.natDegree ≤ Fintype.card ι-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun y hy => (given y hy).degH)
  have roots (x) (hx:x∈S) : eval x Q = 0 := by
    unfold Q
    change evalRingHom x (∑ y ∈ S, H y) = 0
    rw [map_sum]
    exact sum_eq_zero fun y hy => (given y hy).roots _ hx
  have eq : wr (whole f) Q = whole f := by
    unfold Q
    rw [wr_sum]
    calc
      _ = ∑ y ∈ S, whole f * K y := sum_congr rfl fun y hy => (given y hy).identity
      _ = whole f * G := (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [one,mul_one]
  exact tooMany (whole f) Q (by rw [deg_whole,size]) (by rw [deg_whole];omega) eq S large roots

#print axioms assemble

end
end Torus.Pencil.Rows
