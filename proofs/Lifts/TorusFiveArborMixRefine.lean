import TorusFiveArborMixEnough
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

theorem largest {ι κ:Type} {S:Finset ι} {g:ι→κ} {W:Finset κ}
    (N:S.Nonempty) (M:∀x∈S,g x∈W):
    ∃A⊆S,S.card≤W.card*A.card ∧ ∀x∈A,∀y∈A,g x=g y:=by
  obtain ⟨i,I⟩:=N
  obtain ⟨w,_,L⟩:=exists_max_image W (fun b=>(S.filter (fun x=>g x=b)).card) ⟨_,M i I⟩
  refine ⟨_,filter_subset (fun x=>g x=w) S,?_,fun _ X _ Y=>
    Eq.trans (mem_filter.mp X).2 (mem_filter.mp Y).2.symm⟩
  have K:=sum_le_sum L
  rw [←card_eq_sum_card_fiberwise M,sum_const,smul_eq_mul] at K
  exact K

def Narrow (m c:ℕ) (U:F→Point) (S:Finset F):Prop:=
  ∃Z:Finset (ZMod m),Z.card≤c ∧ ∀x∈S,col m (U x)∈Z

def Cluster (q j:ℕ) (U:F→Point) (S:Finset F):Prop:=
  ∃V⊆S,p≤2*V.card ∧ ∀x∈V,∀y∈V,(U x).2≡(U y).2 [ZMOD (q^j:ℕ)]

theorem refine_block (Q:q.Prime) (M:0<m*s) (A:Narrow m c U S)
    (H:Cluster q j U S):
    ∃V⊆S,p≤2*(c*(m*s))*V.card ∧ ∀x∈V,∀y∈V,
      (U x).1≡(U y).1 [ZMOD m] ∧ (U x).2≡(U y).2 [ZMOD (q^j*(m*s):ℕ)]:=by
  obtain ⟨Z,K,L⟩:=A
  obtain ⟨W,R,E,G⟩:=H
  let :NeZero (m*s):=⟨M.ne'⟩
  let g:=fun x=> (col m (U x),digit (m*s) (q^j) (U x))
  have J:W.Nonempty:=card_pos.mp (by have:=Tree.prime p |>.pos;omega)
  have D:∀x∈W,g x∈Z×ˢuniv:=fun x I=>mem_product.mpr ⟨L x (R I),mem_univ _⟩
  obtain ⟨V,Y,B,T⟩:=largest J D
  rw [card_product,card_univ,ZMod.card] at B
  refine ⟨V,Y.trans R,?_,?_⟩
  · rw [mul_assoc 2]
    exact E.trans (Nat.mul_le_mul_left 2 (B.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ K))))
  intro x X y I
  obtain ⟨C,F₁⟩:=Prod.mk.inj (T x X y I)
  exact ⟨(ZMod.intCast_eq_intCast_iff ..).mp C,
    (cast_y (Nat.pow_pos Q.pos) (G _ (Y X) _ (Y I))).mp F₁⟩

#print axioms refine_block

end
end Torus.Mirror.Spin.Mixing
