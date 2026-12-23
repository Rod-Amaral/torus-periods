import TorusFiveArborChoicePick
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

theorem Chosen.transfer (E:Chosen p a m D z w) (am:a≤m)
    (hx:x<p^a) (hy:y<p^a) (xy:x≠y) (R:Shallower p a m z x y):
    ∃d≤D,DeepAt p a m d z y ∧ Fast p a d w x y ∧
      z y≡w y [ZMOD (p:ℤ)^(a+d)]:=by
  obtain ⟨u,_,_,U,P⟩:=E.get x hx
  obtain ⟨v,hv,B,_,Q⟩:=E.get y hy
  obtain ⟨d,I,T,S⟩:=U y hy xy R
  have C:z y≡w y [ZMOD (p:ℤ)^(a+d)]:=by
    rw [Q,Int.modEq_iff_dvd]
    exact T y (hy.trans_le (Nat.pow_le_pow_right (prime p).pos am)) (Nat.ModEq.refl y)
      v hv a le_rfl (mod_nat.mpr B)
  refine ⟨d,I,T,?_,C⟩
  intro j J A K
  rw [P] at K
  exact S _ J A (((C.of_dvd (pow_dvd_pow _ (Nat.add_le_add_right J.le d))).sub_right
    (z u)).dvd_iff.mpr K)

theorem Chosen.short (E:Chosen p a m D z w) (am:a≤m):Short p a D w:=by
  intro x hx y hy j J A
  have Q:x≠y:=by
    rintro rfl
    exact A.2 (by rw [sub_self];exact dvd_zero _)
  rcases Shallower.total p a m z x y with R|R
  · obtain ⟨d,I,_,S,_⟩:=E.transfer am hx hy Q R
    exact S.higher I _ J A
  obtain ⟨d,I,_,S,_⟩:=E.transfer am hy hx Q.symm R
  exact S.symm.higher I _ J A

theorem Chosen.correct (E:Chosen p a m D z w) (am:a≤m)
    (hx:x<p^a) (hy:y<p^a) (xy:x≠y) (O:Shallower p a m z x y)
    (X:x≡i [MOD p^a]) (W:w x=z i)
    (A:(y:ℤ)-x≡R*U [ZMOD (p:ℤ)^a])
    (B:(p:ℤ)*w y-p*w x≡R*V [ZMOD (p:ℤ)^(a+D)]) (n:ℕ):
    ∃l<p^m,∃s:ℤ,y≡l [MOD p^a] ∧ (l:ℤ)-i≡s*U [ZMOD (p:ℤ)^m] ∧
      (p:ℤ)*z l-p*z i≡s*V [ZMOD (p:ℤ)^n]:=by
  obtain ⟨d,I,T,S,C⟩:=E.transfer am hx hy xy O
  have J:=B.of_dvd (pow_dvd_pow _ (Nat.add_le_add_left I a))
  have L:=S.adjustable hx hy xy A J
  have X':(x:ℤ)≡i [ZMOD (p:ℤ)^a]:=by rwa [←Int.natCast_pow,Int.natCast_modEq_iff]
  apply T.finish L am hy ((X'.symm.sub_left (y:ℤ)).trans A) _ n
  rw [←W]
  exact ((C.mul_left (p:ℤ)).sub_right _).trans J

#print axioms Chosen.short
#print axioms Chosen.correct

end Divide

end Chain

end Torus
