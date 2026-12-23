import TorusFiveArborDivideStep
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

theorem finish (E:Deep p a m D z) (L:Adjustable p a D U V) (am:a≤m)
    (hy:y<p^a) (A:(y:ℤ)-x≡R*U [ZMOD (p:ℤ)^a])
    (B:(p:ℤ)*z y-p*z x≡R*V [ZMOD (p:ℤ)^(a+D)]) (n:ℕ):
    ∃l<p^m,∃s:ℤ,y≡l [MOD p^a] ∧ (l:ℤ)-x≡s*U [ZMOD (p:ℤ)^m] ∧
      (p:ℤ)*z l-p*z x≡s*V [ZMOD (p:ℤ)^n]:=by
  obtain ⟨l,hl,s,J,H,K⟩:=iterate (X:=x) (Y:=p*z x) (R:=R) E L am hy
    (by simpa using A.add_left x) (by simpa using B.add_left (p*z x)) (m+n)
  rw [min_eq_right (by omega:m≤a+(m+n))] at H
  rw [←Int.natCast_pow,Int.natCast_modEq_iff] at J
  refine ⟨l,hl,s,J,?_,?_⟩
  · simpa only [add_sub_cancel_left] using H.sub_right x
  simpa only [add_sub_cancel_left] using (K.of_dvd
    (pow_dvd_pow _ (show n≤a+(m+n)+D by omega))).sub_right (p*z x)

theorem project (H:Feasible p m n z) (am:a≤m)
    (E:Deep p a m D z) (S:Short p a D z):Feasible p a (a+D) z:=by
  refine ⟨H.lip,?_⟩
  intro x hx y hy l hl xy xl yl
  rintro ⟨R,T,U,V,A,B,C,G⟩
  simp only [Int.natCast_pow] at A B C G
  have L:=onSlope S hx hy xy A B
  obtain ⟨y',hy',r,I,X₁,Y₁⟩:=finish E L am hy A B n
  obtain ⟨l',hl',t,J,X₂,Y₂⟩:=finish E L am hl C G n
  have hx':=hx.trans_le (Nat.pow_le_pow_right (prime p).pos am)
  have ne₁:x≠y':=by rintro rfl;exact xy (I.symm.eq_of_lt_of_lt hx hy)
  have ne₂:x≠l':=by rintro rfl;exact xl (J.symm.eq_of_lt_of_lt hx hl)
  have ne₃:y'≠l':=by rintro rfl;exact yl ((I.trans J.symm).eq_of_lt_of_lt hy hl)
  apply H.free _ hx' _ hy' _ hl' ne₁ ne₂ ne₃
  exact ⟨r,t,U,V,by rwa [Int.natCast_pow],by rwa [Int.natCast_pow],
    by rwa [Int.natCast_pow],by rwa [Int.natCast_pow]⟩

#print axioms finish
#print axioms project

end Divide

end Chain

end Torus
