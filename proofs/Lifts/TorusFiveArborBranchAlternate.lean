import TorusFiveArborBranchBridge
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

omit [Fact p.Prime] in
theorem Step.next (Q:q.Prime) (G:q∣m) (Z:Step m q b j U R T):
    Cluster q (j+1) R T:=by
  obtain ⟨V,⟨u,J⟩,E,W,Y,L,D⟩:=Z
  have B (v:F) (I:v∈W):(R v).2≡(U u).2 [ZMOD (q^(j+1):ℕ)]:=by
    obtain ⟨x,O,y,I₁,H⟩:=D v I
    have B₁:(R v).2≡(U x).2 [ZMOD (q^(j+1):ℕ)]:=force Q (s:=1) (E y I₁ x O).1
      (by simpa using (E y I₁ x O).2) (by simpa using H)
    apply B₁.trans
    exact (E x O u J).2.of_dvd (Int.natCast_dvd_natCast.mpr
      (by rw [pow_succ];exact Nat.mul_dvd_mul_left _ G))
  exact ⟨W,Y,L,fun x I y I₁=>(B x I).trans (B y I₁).symm⟩

theorem Step.last (Z:Step m q b b U R T):False:=by
  obtain ⟨V,_,E,W,_,L,D⟩:=Z
  obtain ⟨v,I⟩:=card_pos.mp (show 0<W.card by have:=Tree.prime p |>.pos;omega)
  obtain ⟨x,O,y,I₁,H⟩:=D v I
  have R₁:=(E y I₁ x O).2.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _))
  exact H ⟨0,1,(R v).1-(U x).1,(R v).2-(U x).2,by simpa using (E y I₁ x O).1.sub_right (U x).1,
    by simpa using R₁.sub_right (U x).2,by simp,by simp⟩

theorem Thins.alternate (J:Thins p r s t d) (C:(m*q^b).Coprime (r*s))
    (H:Arc (Parabola.graph f)) (K:Arc (Parabola.graph g))
    (Q:q.Prime) (M:0<m) (G:q∣m)
    (A:Common (m*r) U S) (B:Common (m*r) R T)
    (P:Enough p (m*t) (d+l)) (I:p≤S.card+l) (Y:p≤T.card+l)
    (L:Safe (m*r) (q^b*s) f g U R S T) (E:Safe (m*r) (q^b*s) g f R U T S):f=g:=by
  by_contra N
  have W (j:ℕ):Cluster q j U S ∧ Cluster q j R T:=by
    induction j with
    | zero=>exact ⟨start_cluster _ _ P (by omega),start_cluster _ _ P (by omega)⟩
    | succ j ih=>exact ⟨Step.next Q G (J.bridge C K H (Ne.symm N) Q M B P I E ih.2),
        Step.next Q G (J.bridge C H K N Q M A P Y L ih.1)⟩
  exact Step.last (J.bridge C H K N Q M A P Y L (W b).1)

#print axioms Thins.alternate

end Branch

end
end Torus.Mirror.Spin.Mixing
