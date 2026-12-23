import TorusFiveArborOrbitRayBrookWords
namespace Torus.Duplex.Ridge.Brook
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


set_option exponentiation.threshold 650000 in
omit [Fact q.Prime] in
theorem no_mass (H:16≤K) (Q:K^30000<q) (L:q≤K^44*m)
    (M:m*((m-1)*m)≤K^(65*434)*q^2*2):False:=by
  have E:K^44<q:=(Nat.pow_le_pow_right (n:=K) (by omega) (by decide:44≤30000)).trans_lt Q
  have R:2≤m:=by
    by_contra! h
    exact E.not_ge (L.trans ((Nat.mul_le_mul_left _ (show m≤1 by omega)).trans (by rw [mul_one])))
  have A:m^3≤K^(65*434)*q^2*4:=by
    have I:m≤2*(m-1):=by omega
    generalize K^(65*434)=b at M ⊢
    nlinarith only [M,Nat.mul_le_mul_left (m^2) I]
  have C:q^3≤K^132*(K^(65*434)*q^2*4):=by
    have B:=Nat.pow_le_pow_left L 3
    rw [mul_pow,←pow_mul] at B
    exact B.trans (Nat.mul_le_mul_left _ A)
  have D:q≤K^132*K^(65*434)*4:=by
    have P:0<q:=by omega
    apply Nat.le_of_mul_le_mul_right _ (pow_pos P 2)
    rw [←pow_succ']
    exact C.trans (le_of_eq (by ac_rfl))
  apply Q.not_ge
  refine D.trans ((Nat.mul_le_mul_left _ (show 4≤K by omega)).trans ?_)
  rw [←pow_add,←pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem Strong.word_bound (L:Strong B K) (n:ℕ):
    (steps B n).card*(((steps B n).card-1)*(steps B n).card)≤K^(65*(n+(1+n+1)+n))*q^2*2:=by
  have W:=L.words n (steps B n) (fun _ J=>step.mp J)
  rw [card_erase_of_mem (step.mpr (by rw [trn_zero];exact L.identity n))] at W
  exact W.trans (Nat.mul_le_mul_right _ (L.upper _))

set_option exponentiation.threshold 650000 in
theorem Strong.translation_zero (L:Strong B K) (I:trn x∈B^16):x=0:=by
  by_contra H
  exact no_mass L.big L.huge (L.translations H I) (L.word_bound 144)

end
end Torus.Duplex.Ridge.Brook
