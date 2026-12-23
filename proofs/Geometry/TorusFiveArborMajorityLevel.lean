import TorusFiveArborMajorityProject
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

theorem descend (J:j₀<a) (P:(p:ℤ)^j₀∣W*X)
    (Q:¬(p:ℤ)^(j₀+d+1)∣W*Y):
    ∃t<a,(p:ℤ)^t∣X ∧ ¬(p:ℤ)^(t+d+1)∣Y:=by
  obtain ⟨b,_,E⟩:=order_below (show ¬(p:ℤ)^(j₀+d+1)∣W from
    fun G=>Q (dvd_mul_of_dvd_left G _))
  refine ⟨j₀-b,by omega,?_,?_⟩
  · rcases le_total b j₀ with B|B
    · apply remove E
      rw [Nat.sub_add_cancel B,mul_comm]
      exact P
    simp [Nat.sub_eq_zero_of_le B]
  intro V
  apply Q
  apply dvd_trans (pow_dvd_pow _ (show j₀+d+1≤b+(j₀-b+d+1) by omega))
  rw [pow_add _ b]
  exact mul_dvd_mul E.1 V

theorem earlier (G:Gap p a D A B) (F:First p A B C)
    (L:Line (p^a) (p^(a+D)) A B C) (K:Gap p a d B C) (dD:d≤D):
    Gap p a d A B:=by
  obtain ⟨W,P,Q⟩:=coordinate G F L
  have I:C.1-B.1≡(W-1)*(B.1-A.1) [ZMOD (p:ℤ)^a]:=by
    simpa only [sub_mul,one_mul,sub_sub_sub_cancel_right] using P.sub_right (B.1-A.1)
  have J:C.2-B.2≡(W-1)*(B.2-A.2) [ZMOD (p:ℤ)^(a+D)]:=by
    simpa only [sub_mul,one_mul,sub_sub_sub_cancel_right] using Q.sub_right (B.2-A.2)
  obtain ⟨j,V,T,N⟩:=K
  exact descend V ((I.of_dvd (pow_dvd_pow _ V.le)).dvd_iff.mp T)
    (mt (J.of_dvd (pow_dvd_pow _ (by omega:j+d+1≤a+D))).dvd_iff.mpr N)

omit [Fact p.Prime] in
theorem lowerLine (L:Line (p^a) (p^(a+D)) A B C) (dD:d≤D):
    Line (p^a) (p^(a+d)) A B C:=by
  obtain ⟨x,y,u,v,P,Q,R,T⟩:=L
  have E:=Int.ofNat_dvd.mpr (pow_dvd_pow p (Nat.add_le_add_left dD a))
  exact ⟨x,y,u,v,P,Q.of_dvd E,R,T.of_dvd E⟩

#print axioms earlier

end Majority

end Pivot

end Torus.Compression
