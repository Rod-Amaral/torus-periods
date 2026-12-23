import TorusFiveArborBranchDepth
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ZMod p} {q j:ℕ} {U R:ZMod p→Point}

open Torus.TwoRows
variable {c s l:ℕ}

namespace Branch
variable {h a₁ b₁ u₁ t₁:ℕ}

theorem choose_level (U R:F→Point) (N:S.Nonempty) (M:0<m) (Q:0<q)
    (D:d<p) (V:p≤c*(d+1)) (b:ℕ):
    ∃A⊆S,A.Nonempty ∧ S.card≤((b+1)*(c*m))*A.card ∧
      ∃j≤b,(∀x∈A,∀y∈A,(U x).2≡(U y).2 [ZMOD (q^j*m:ℕ)]) ∧
        ∀x∈A,j<b → (group R (q^(j+1)) (TwoRows.row (q^(j+1)) (U x))).card≤d:=by
  obtain ⟨w,L⟩:=select (U:=U) q b R D
  obtain ⟨T,J,K,E⟩:=largest (g:=w) (W:=range (b+1)) N
    (fun x _=>mem_range.mpr (Nat.lt_succ_iff.mpr (L x).1))
  rw [card_range] at K
  have B:T.Nonempty:=card_pos.mp (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at K
    exact (not_lt_of_ge K) (card_pos.mpr N))
  obtain ⟨t,I⟩:=B
  let j:=w t
  let :NeZero m:=⟨M.ne'⟩
  let :NeZero q:=⟨Q.ne'⟩
  let g:=fun x=>(TwoRows.row (q^j) (U x),digit m (q^j) (U x))
  have W:∀x∈T,g x∈heavy R (q^j) d×ˢuniv:=by
    intro x X
    have H:=(L x).2.1
    rw [E x X t I] at H
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,H⟩,mem_univ _⟩
  obtain ⟨A,Y,H,Z⟩:=largest ⟨t,I⟩ W
  rw [card_product,card_univ,ZMod.card] at H
  have A₁:A.Nonempty:=card_pos.mp (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at H
    exact (not_lt_of_ge H) (card_pos.mpr ⟨t,I⟩))
  have C:(heavy R (q^j) d).card≤c:=
    Nat.le_of_mul_le_mul_right ((count _ _ _).trans V) (by omega)
  refine ⟨A,Y.trans J,A₁,?_,j,(L t).1,?_,?_⟩
  · rw [mul_assoc (b+1)]
    exact K.trans (Nat.mul_le_mul_left _ (H.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ C))))
  · intro x X y R₁
    obtain ⟨G₁,G₂⟩:=Prod.mk.inj (Z x X y R₁)
    exact (cast_y (Nat.pow_pos Q) ((ZMod.intCast_eq_intCast_iff ..).mp G₁)).mp G₂
  intro x X
  have G:=(L x).2.2
  rw [E x (Y X) t I] at G
  exact G

#print axioms choose_level

end Branch

end
end Torus.Mirror.Spin.Mixing
