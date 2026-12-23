import TorusFiveArborBranchLevel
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

theorem power (Q:q.Prime) (M:0<m) (A:q∣m)
    (D:d<p) (V:p≤c*(d+1)) (b:ℕ):Thins p m (q^b) ((b+1)*(c*m)) d:=by
  intro U R S N K
  obtain ⟨W,Y,T,L,j,J,E,G⟩:=choose_level U R N M Q.pos D V b
  refine ⟨W,Y,T,L,?_⟩
  rcases J.eq_or_lt with rfl|J
  · refine ⟨∅,by simp,?_⟩
    intro x X y H v _
    have Z:=K y (Y H) x (Y X)
    have B:=(E y H x X).of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _))
    exact ⟨0,1,(R v).1-(U x).1,(R v).2-(U x).2,by simpa using Z.sub_right (U x).1,
      by simpa using B.sub_right (U x).2,by simp,by simp⟩
  obtain ⟨w,I⟩:=T
  refine ⟨_,G w I J,?_⟩
  intro x X y H v B
  by_contra Z
  have P₁:(R v).2≡(U x).2 [ZMOD (q^(j+1):ℕ)]:=
    force (s:=1) Q (K _ (Y H) _ (Y X)) (by simpa using E y H x X) (by simpa using Z)
  have P₂:=(E x X w I).of_dvd (Int.natCast_dvd_natCast.mpr
    (show q^(j+1)∣q^j*m by rw [pow_succ];exact Nat.mul_dvd_mul_left _ A))
  exact B (mem_filter.mpr ⟨mem_univ _,(ZMod.intCast_eq_intCast_iff ..).mpr (P₁.trans P₂)⟩)

theorem identity (r:ℕ):Thins p 1 r 1 0:=by
  intro U R S N _
  refine ⟨S,Subset.rfl,N,by simp,∅,by simp,?_⟩
  intro x _ y _ v _
  exact ⟨(U y).2-(U x).2,(R v).2-(U x).2,0,1,by simp [Int.modEq_one]⟩

omit [Fact p.Prime] in
theorem Common.restrict (K:Common m U S) (B:V⊆S) (L:a∣m):Common a U V:=
  fun _ X _ Y=>(K _ (B X) _ (B Y)).of_dvd (Int.natCast_dvd_natCast.mpr L)

theorem Thins.product (C:(m*n).Coprime (a*b)) (K:Thins p m n t d) (L:Thins p a b k e):
    Thins p (m*a) (n*b) (t*k) (d+e):=by
  intro U R S N P
  obtain ⟨V,Y,B,G,D,X,L₁⟩:=K U R S N (P.restrict Subset.rfl (dvd_mul_right _ _))
  obtain ⟨W,Z,I,J,E,H,L₂⟩:=L U R V B (P.restrict Y (dvd_mul_left _ _))
  refine ⟨W,Z.trans Y,I,by rw [mul_assoc];exact G.trans (Nat.mul_le_mul_left _ J),
    D∪E,(card_union_le _ _).trans (Nat.add_le_add X H),?_⟩
  intro x A y Y₁ v T
  simp only [mem_union,not_or] at T
  exact (Torus.split C _ _ _).mpr ⟨L₁ x (Z A) y (Z Y₁) v T.1,L₂ x A y Y₁ v T.2⟩

#print axioms power
#print axioms Thins.product

end Branch

end
end Torus.Mirror.Spin.Mixing
