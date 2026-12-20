import TorusPencilSeries

/-!
A polynomial of degree p cannot admit a rational primitive of the
specified form when it has two distinct roots.
-/
namespace Torus.Pencil
open Finset Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ι : Type}

def wr (F H : (ZMod p)[X]) := F * derivative H - derivative F * H

theorem wr_sum (F : (ZMod p)[X]) (s : Finset ι) (G : ι → (ZMod p)[X]) :
    wr F (∑ i ∈ s, G i) = ∑ i ∈ s, wr F (G i) := by
  simp only [wr,derivative_sum,Finset.mul_sum,sum_sub_distrib]

theorem integrate (B : (ZMod p)[X]) (y c : ZMod p) (m j : ℕ)
    (hj : j+1 < m) (hm : m ≤ p) :
    let z := X - C y
    let d := c / ((↑(j+1) : ZMod p) - m)
    wr (z^m * B) (C d * B * z^(j+1)) = z^m * B * (C c * B * z^j) := by
  intro z d
  have hn : (↑(j+1) : ZMod p) - m ≠ 0 := by
    intro he
    have hh : ((↑(m-(j+1)) : ZMod p)) = 0 := by
      rw [Nat.cast_sub hj.le,← sub_eq_zero.mp he,sub_self]
    have div := (ZMod.natCast_eq_zero_iff _ _).mp hh
    have := Nat.le_of_dvd (by omega : 0 < m-(j+1)) div
    omega
  have e : C d * (C (↑(j+1) : ZMod p) - C (m : ZMod p)) = (C c : (ZMod p)[X]) := by
    rw [← map_sub,← map_mul,div_mul_cancel₀ _ hn]
  have dz : derivative z = 1 := derivative_X_sub_C y
  have top : z^(m-1)*z = z^m := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  unfold wr
  rw [derivative_mul,derivative_mul,derivative_C,derivative_pow,derivative_mul,
    derivative_pow,dz,Nat.add_sub_cancel]
  rw [← e,pow_succ z j]
  linear_combination -(C d * C (m : ZMod p) * B^2 * z^j) * top

theorem impossible (F H : (ZMod p)[X]) (deg : F.natDegree = p)
    (low : H.natDegree < p) (eq : wr F H = F)
    {x y : ZMod p} (ne : x ≠ y) (hx : eval x H = 0) (hy : eval y H = 0) : False := by
  have hp := (Torus.Tree.prime p).two_le
  have nf : F ≠ 0 := by intro hf; rw [hf,natDegree_zero] at deg;omega
  have nh : H ≠ 0 := by
    intro hh
    rw [hh,wr,map_zero,mul_zero,mul_zero,sub_zero] at eq
    exact nf eq.symm
  have hi : 2 ≤ H.natDegree := by
    by_contra! h
    apply nh
    let s : Finset (ZMod p) := {x,y}
    refine H.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f:=fun i : ↥s => i.val) Subtype.val_injective ?_ ?_
    · intro i
      have hh : i.val = x ∨ i.val = y := (mem_insert.mp i.property).imp_right mem_singleton.mp
      rcases hh with h|h
      · exact h.symm ▸ hx
      · exact h.symm ▸ hy
    rw [Fintype.card_coe]
    simpa [s,ne] using h
  have df : (derivative F).natDegree ≤ p-2 := by
    have h := natDegree_derivative_le (p:=F)
    have c : (derivative F).coeff (p-1) = 0 := by
      rw [coeff_derivative,← Nat.cast_add_one,Nat.sub_one_add_one (Torus.Tree.prime p).ne_zero,
        ZMod.natCast_self,mul_zero]
    by_contra! bad
    have he : (derivative F).natDegree = p-1 := by omega
    rw [← he,coeff_natDegree] at c
    have nx : derivative F ≠ 0 := by intro hf; rw [hf,natDegree_zero] at he;omega
    exact (leadingCoeff_ne_zero.mpr nx) c
  have c : (derivative H).coeff (H.natDegree-1) ≠ 0 := by
    rw [coeff_derivative,← Nat.cast_add_one,Nat.sub_one_add_one (by omega),coeff_natDegree]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr nh) (fun h => low.not_ge
      (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)))
  have dh := le_natDegree_of_ne_zero c
  have nd : derivative H ≠ 0 := fun h => c (by rw [h,coeff_zero])
  have left := natDegree_mul nf nd
  have right := natDegree_mul_le (p:=derivative F) (q:=H)
  have both := natDegree_add_le (p:=F) (q:=derivative F * H)
  unfold wr at eq
  rw [← sub_eq_iff_eq_add.mp eq] at both
  omega

end
end Torus.Pencil
