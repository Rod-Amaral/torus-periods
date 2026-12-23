import TorusFiveArborBranchWhole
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

variable {r:ℕ}

def Step (m q b j:ℕ) (U R:F→Point) (T:Finset F):Prop:=
  ∃V:Finset F,V.Nonempty ∧
    (∀x∈V,∀y∈V,(U x).1≡(U y).1 [ZMOD m] ∧ (U x).2≡(U y).2 [ZMOD (q^j*m:ℕ)]) ∧
    ∃W⊆T,p≤2*W.card ∧ ∀v∈W,∃x∈V,∃y∈V,¬Line m (q^b) (U x) (U y) (R v)

omit [Fact p.Prime] in
theorem narrow (K:Common m U S) (B:S.Nonempty):Narrow m 1 U S:=by
  obtain ⟨i,I⟩:=B
  exact ⟨{col m (U i)},by simp,fun x X=>mem_singleton.mpr
    ((ZMod.intCast_eq_intCast_iff ..).mpr (K x X i I))⟩

theorem Thins.bridge (J:Thins p r s t d) (C:(m*q^b).Coprime (r*s))
    (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g)) (N:f≠g)
    (Q:q.Prime) (M:0<m) (A:Common (m*r) U S)
    (P:Enough p (m*t) (d+l)) (B:p≤T.card+l)
    (L:Safe (m*r) (q^b*s) f g U R S T) (E:Cluster q j U S):Step m q b j U R T:=by
  have E₁:S.Nonempty:=by
    obtain ⟨V,Z,G,_⟩:=E
    exact (card_pos.mp (by have:=Tree.prime p |>.pos;omega:0<V.card)).mono Z
  obtain ⟨V,Z,G,F₁⟩:=refine_block (s:=1) Q (by simpa)
    (narrow (A.restrict Subset.rfl (dvd_mul_right _ _)) E₁) E
  simp only [one_mul,mul_one] at G F₁
  have I:V.Nonempty:=card_pos.mp (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at G
    have:=Tree.prime p |>.pos
    omega)
  obtain ⟨Y,X,Y₁,W,D,D₁,F₂⟩:=J U R V I (A.restrict Z (dvd_mul_left _ _))
  have A₁:p≤2*(m*t)*Y.card:=by
    rw [←mul_assoc,mul_assoc (2*m)]
    exact G.trans (Nat.mul_le_mul_left _ W)
  have B₁:p≤(T \ D).card+(d+l):=by
    have:=le_card_sdiff D T
    omega
  obtain ⟨T₁,S₁,Q₁,S₂,T₂⟩:=part H K N P A₁ B₁
  refine ⟨V,I,F₁,T₁,S₁.trans sdiff_subset,Q₁,?_⟩
  intro v I₁
  obtain ⟨x,O,y,I₂,NE,R₁⟩:=T₂ v I₁
  obtain ⟨E₂,E₃⟩:=mem_sdiff.mp (S₁ I₁)
  exact ⟨x,X O,y,X I₂,fun h=>L x (Z (X O)) y (Z (X I₂)) NE _ E₂
    (mem_regular.mp (S₂ I₁)) R₁ ((Torus.split C _ _ _).mpr ⟨h,F₂ x O y I₂ v E₃⟩)⟩

#print axioms Thins.bridge

end Branch

end
end Torus.Mirror.Spin.Mixing
