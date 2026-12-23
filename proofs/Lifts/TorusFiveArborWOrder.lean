import TorusFiveArborWBound
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {f:Fin r→Polynomial (ZMod p)} {g h:Polynomial (ZMod p)} {z:ZMod p}

def Uses (f:Fin r→Poly) (g:Poly) : Prop :=
  ∃u:Fin r→F, g=∑i,C (u i)*f i

theorem iterates (D:h^a ∣ g) (j:ℕ) : h^(a-j) ∣ derivative^[j] g:=by
  induction j with
  | zero=>simpa using D
  | succ j ih=>
    rw [Function.iterate_succ_apply',←Nat.sub_sub]
    exact pow_sub_one_dvd_derivative_of_pow_dvd ih

theorem det_row (M:Matrix (Fin r) (Fin r) Poly) (i:Fin r) (D:∀j,h∣M i j) :
    h ∣ M.det :=by
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  apply dvd_trans _ (dvd_prod_of_mem _ (mem_univ (σ.symm i)))
  rw [Equiv.apply_symm_apply]
  exact D _

theorem forces (U:Uses f g) (N:g≠0) (D:h^a ∣ g) :
    h^(a-(r-1)) ∣ wr f:=by
  obtain ⟨u,T⟩:=U
  have E:∃i,u i≠0:=by
    by_contra! L
    simp [T,L] at N
  obtain ⟨i,I⟩:=E
  let c:=fun i=>C (u i)
  let A:=(matrix f).updateRow i (∑j,c j • (matrix f) j)
  have V (j): A i j=derivative^[j.val] g:=by
    simp only [A,Matrix.updateRow_self,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c,
      matrix,Matrix.of_apply,T,iterate_derivative_sum,iterate_derivative_C_mul]
  have B:h^(a-(r-1))∣A.det:=by
    apply det_row _ i
    intro j
    rw [V j]
    exact (pow_dvd_pow _ (by have:=j.isLt;omega:a-(r-1)≤a-j.val)).trans (iterates D _)
  rw [show A.det=c i • wr f from Matrix.det_updateRow_sum (matrix f) i c,smul_eq_mul] at B
  have L:=dvd_mul_of_dvd_left B (C (u i)⁻¹)
  simpa only [c,mul_comm (C (u i)) (wr f),mul_assoc,←map_mul,mul_inv_cancel₀ I,map_one,
    mul_one] using L

theorem roots_le (g:Poly) : (∑z:F,rootMultiplicity z g) ≤ g.natDegree:=by
  simp_rw [←count_roots]
  rw [Multiset.sum_count_eq_card (fun _ _=>mem_univ _)]
  exact card_roots' g

theorem account (N:wr f≠0) (e:F→ℕ)
    (H:∀z:F,0<e z → ∃g:Poly,Uses f g ∧ g≠0 ∧ (X-C z)^(e z)∣g) :
    (∑z:F,e z)≤(wr f).natDegree+(univ.filter fun z:F=>0<e z).card*(r-1):=by
  let S:=univ.filter fun z:F=>0<e z
  have A (z:F) (I:z∈S) : e z≤rootMultiplicity z (wr f)+(r-1):=by
    obtain ⟨g,U,K,D⟩:=H z (mem_filter.mp I).2
    have :=(le_rootMultiplicity_iff N).mpr (forces U K D)
    omega
  have L:=sum_le_sum A
  rw [sum_add_distrib,sum_const,smul_eq_mul] at L
  have Y:(∑z:F,e z)=∑z∈S,e z:=(sum_subset (subset_univ _)
    (fun z Z W=>Nat.eq_zero_of_not_pos fun Q=>W (mem_filter.mpr ⟨Z,Q⟩))).symm
  rw [Y]
  exact L.trans (Nat.add_le_add_right ((sum_le_sum_of_subset (subset_univ _)).trans
    (roots_le _)) _)

end
end Torus.Projection.Energy.Wronski
