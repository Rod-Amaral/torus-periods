import TorusFiveArborAntiTriple
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ}
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}


namespace Opposite
variable {d₀ e h:ℕ} {A₀ B₀ C₀:Point}

variable {x y z:Item m p}

theorem row (H:special x.1):(side q r x).2=high (m^m) q r (2*p) (number x):=by
  simp [side,height,H.1,H.2]

theorem unequal (R:1<s) (E:special x.1) (J:special z.1) (I:x.1.2≠z.1.2):
    ¬(side q r x).1≡(side q r z).1 [ZMOD s]:=by
  have:=E.2
  have:=J.2
  intro L
  change (x.1.2.val:ℤ)≡z.1.2.val [ZMOD s] at L
  exact I (Fin.ext ((Int.natCast_modEq_iff.mp L).eq_of_lt_of_lt (by omega) (by omega)))

theorem pair_special (Q:1<q) (R:1<r) (G:q.Coprime r) (M:m=q*r)
    (I:x≠y) (J:x.1=y.1) (L:x.1≠z.1) (E:base x.1=base z.1):
    ¬Line m (m^m*m^(2*p)) (side q r x) (side q r y) (side q r z):=by
  obtain ⟨X,Z,D⟩:=labels L E
  have Y:special y.1:=J ▸ X
  have n:number x≠number y:=by
    intro W
    apply I
    refine Prod.ext J ?_
    unfold number at W
    rw [J] at W
    omega
  have U:number x<2*p:=by have:=X.2;unfold number;omega
  have V:number y<2*p:=by have:=Y.2;unfold number;omega
  have A:0<m^m:=by
    have B:0<m:=by have:=x.1.2.isLt;omega
    positivity
  have T:y.1.2≠z.1.2:=by rwa [←J]
  subst m
  exact oppose Q R G A (row X) (row Y) (row Z) n U V (unequal Q X Z D)
    (unequal Q Y Z T) (unequal R X Z D) (unequal R Y Z T)

#print axioms pair_special

end Opposite

end Torus.Projection.Box.Copies.Secant
