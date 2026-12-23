import TorusFiveArborWLead
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


def tri (r:ℕ) := ∑i∈range r,i

theorem tri_bound (s:Finset ℕ) : tri s.card ≤ ∑i∈s,i :=by
  induction s using Finset.strongInductionOn with
  | _ s ih=>
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h,tri]
    let m:=s.max' h
    have M:m∈s:=max'_mem _ _
    have S:s⊆range (m+1):=fun _ J=>mem_range.mpr (Nat.lt_succ_iff.mpr (le_max' _ _ J))
    have L:=(card_le_card S).trans_eq (card_range _)
    have I:=ih _ (erase_ssubset M)
    have R:s.card=(s.erase m).card+1:=(card_erase_add_one M).symm
    rw [R,tri,sum_range_succ,←sum_erase_add _ _ M]
    exact Nat.add_le_add I (by omega)

theorem deg_bound (v:Fin r→ℕ) (D:∀i,v i≤d) (H:Function.Injective v) :
    (∑i,v i)+tri r≤r*d:=by
  let h:=fun i=>d-v i
  have K:Function.Injective h:=by
    intro i j E
    apply H
    have :=D i
    have :=D j
    unfold h at E
    omega
  have J:=tri_bound (univ.image h)
  rw [card_image_of_injective _ K,card_univ,Fintype.card_fin,sum_image K.injOn] at J
  apply (Nat.add_le_add_left J (∑i,v i)).trans
  rw [←sum_add_distrib]
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    (sum_le_sum (s:=univ) (f:=fun i=>v i+h i) (g:=fun _=>d)
      (fun i _=>by have:=D i;dsimp [h];omega))

def matrix (f:Fin r→Poly) : Matrix (Fin r) (Fin r) Poly :=
  Matrix.of fun i j=>derivative^[j.val] (f i)

def wr (f:Fin r→Poly) := (matrix f).det

theorem relation (f:Fin r→Poly) : (frame f).det=X^(tri r)*wr f :=by
  have K:tri r=∑j:Fin r,j.val:=(Fin.sum_univ_eq_sum_range id r).symm
  rw [K,←prod_pow_eq_pow_sum,wr,←Matrix.det_mul_row]
  simp only [frame,matrix,scaled,Matrix.of_apply,mul_comm]

theorem bound (f:Fin r→Poly) (D:∀i,(f i).natDegree≤d)
    (H:Function.Injective fun i=>(f i).natDegree)
    (N:∀i, f i≠0) (P:d<p) :
    wr f≠0 ∧ (wr f).natDegree+r*(r-1)≤r*d :=by
  have E:Function.Injective fun i=>((f i).natDegree:F):=by
    intro i j Q
    apply H
    exact (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp Q).eq_of_lt_of_lt
      ((D i).trans_lt P) ((D j).trans_lt P)
  have B:(frame f).det≠0:=by
    have L:=(mul_ne_zero (a:=∏i,(f i).leadingCoeff) (prod_ne_zero_iff.mpr (fun i _=>leadingCoeff_ne_zero.mpr (N i)))
      (Matrix.det_vandermonde_ne_zero_iff.mpr E))
    rw [←frame_top f] at L
    exact fun G=>L (by rw [G,coeff_zero])
  have W:wr f≠0:=fun M=>B (by rw [relation,M,mul_zero])
  have L:=deg_det (frame f) (fun i=>(f i).natDegree) (fun i j=>scaled_le (f i) j.val)
  rw [relation,natDegree_mul (pow_ne_zero _ X_ne_zero) W,natDegree_X_pow] at L
  have Y:=deg_bound _ D H
  have G:tri r*2=r*(r-1):=sum_range_id_mul_two r
  exact ⟨W,by omega⟩

end
end Torus.Projection.Energy.Wronski
