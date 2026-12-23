import TorusFiveArborAntiLow
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}


namespace Opposite
variable {d₀ e h:ℕ} {A₀ B₀ C₀:Point}

variable {x y z:Item m p}

theorem triple (N:m^m∣n) (L:x.1≠y.1) (E:x.1≠z.1) (V:y.1≠z.1)
    (H:Line m n (side q r x) (side q r y) (side q r z)):False:=by
  have Y:=rotate H
  have Z:=rotate Y
  have K:x.1.1=y.1.1 ∧ y.1.1=z.1.1:=by
    by_cases A:x.1.1=y.1.1
    · exact ⟨A,by by_contra B;exact L (bit N (by omega) A Z)⟩
    by_cases B:y.1.1=z.1.1
    · exact False.elim (V (bit N A B H))
    exact False.elim (E.symm (bit N B (by omega) Y))
  have A:¬(step x.1<step y.1 ∧ step x.1<step z.1):=fun a=>V (low N K.1 K.2 a.1 a.2 H)
  have B:¬(step y.1<step z.1 ∧ step y.1<step x.1):=fun a=>
    E.symm (low N K.2 (K.1.trans K.2).symm a.1 a.2 Y)
  have C:¬(step z.1<step x.1 ∧ step z.1<step y.1):=fun a=>
    L (low N (K.1.trans K.2).symm K.1 a.1 a.2 Z)
  simp only [Ne,Prod.ext_iff,Fin.ext_iff,step] at A B C L E V K
  split_ifs at A B C <;>omega

theorem labels (I:x.1≠y.1) (E:base x.1=base y.1):
    special x.1 ∧ special y.1 ∧ x.1.2≠y.1.2:=by
  have T (a:Place m):a.1.val*m=0 ∧ a.1.val=0 ∨ a.1.val*m=m ∧ a.1.val=1:=by
    have:a.1.val=0 ∨ a.1.val=1:=by omega
    rcases this with K|K <;>simp [K]
  have:=T x.1
  have:=T y.1
  simp only [base,special,Ne,Prod.ext_iff,Fin.ext_iff] at E I ⊢
  split_ifs at E <;>omega

theorem below (x:Place m):base x<2*m:=by
  have H:x.1.val*m≤m:=by simpa using Nat.mul_le_mul_right m (show x.1.val≤1 by omega)
  have:=x.2.isLt
  unfold base
  split <;>omega

#print axioms triple

end Opposite

end Torus.Projection.Box.Copies.Secant
