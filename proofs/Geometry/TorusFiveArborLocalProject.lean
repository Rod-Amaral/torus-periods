import TorusFiveArborLocalLift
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

def Fast (p a D:ℕ) (z:ℕ→ℤ) (x y:ℕ):Prop:=
  ∀j<a,Exact p j ((y:ℤ)-x) → ¬(p:ℤ)^(j+D)∣z y-z x

omit [Fact p.Prime] in
theorem Fast.symm (S:Fast p a D z x y):Fast p a D z y x:=by
  intro j J A Q
  apply S j J
  · rw [←neg_sub]
    exact ⟨dvd_neg.mpr A.1,fun T=>A.2 (dvd_neg.mp T)⟩
  rw [←neg_sub]
  exact dvd_neg.mpr Q

theorem Fast.adjustable (S:Fast p a D z x y) (hx:x<p^a) (hy:y<p^a) (ne:x≠y)
    (A:(y:ℤ)-x≡R*U [ZMOD (p:ℤ)^a])
    (B:(p:ℤ)*z y-p*z x≡R*V [ZMOD (p:ℤ)^(a+D)]):
    Adjustable p a D U V:=by
  obtain ⟨j,J,E⟩:=order_below (show ¬(p:ℤ)^a∣(y:ℤ)-x from fun E=>
    ne ((mod_nat.mp E).eq_of_lt_of_lt hx hy))
  apply adjust (R:=R) J ((A.of_dvd (pow_dvd_pow _ J.le)).dvd_iff.mp E.1)
  intro Q
  have C:=(B.of_dvd (pow_dvd_pow _ (show j+D+1≤a+D by omega))).dvd_iff.mpr Q
  rw [←mul_sub,pow_succ',Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)] at C
  exact S j J E C

theorem anchor (H:Feasible p m n z) (am:a≤m)
    (hx:x<p^a) (hy:y<p^a) (hl:l<p^a) (xy:x≠y) (xl:x≠l) (yl:y≠l)
    (E:DeepAt p a m D z y) (F:DeepAt p a m D z l) (S:Fast p a D z x y):
    ¬Line (p^a) (p^(a+D)) (pt p z x) (pt p z y) (pt p z l):=by
  rintro ⟨R,T,U,V,A,B,C,G⟩
  simp only [Int.natCast_pow] at A B C G
  have L:=S.adjustable hx hy xy A B
  obtain ⟨y',hy',r,I,X₁,Y₁⟩:=E.finish L am hy A B n
  obtain ⟨l',hl',t,J,X₂,Y₂⟩:=F.finish L am hl C G n
  have hx':=hx.trans_le (Nat.pow_le_pow_right (prime p).pos am)
  have ne₁:x≠y':=by rintro rfl;exact xy (I.symm.eq_of_lt_of_lt hx hy)
  have ne₂:x≠l':=by rintro rfl;exact xl (J.symm.eq_of_lt_of_lt hx hl)
  have ne₃:y'≠l':=by rintro rfl;exact yl ((I.trans J.symm).eq_of_lt_of_lt hy hl)
  apply H.free _ hx' _ hy' _ hl' ne₁ ne₂ ne₃
  exact ⟨r,t,U,V,by rwa [Int.natCast_pow],by rwa [Int.natCast_pow],
    by rwa [Int.natCast_pow],by rwa [Int.natCast_pow]⟩

theorem rotateLine {A B C:Point} (L:Line m n A B C):Line m n B C A:=by
  obtain ⟨r,t,u,v,X,Y,W,Z⟩:=L
  refine ⟨t-r,-r,u,v,?_,?_,?_,?_⟩
  · simpa only [sub_sub_sub_cancel_right,sub_mul] using W.sub X
  · simpa only [sub_sub_sub_cancel_right,sub_mul] using Z.sub Y
  · simpa only [neg_sub,neg_mul] using X.neg
  simpa only [neg_sub,neg_mul] using Y.neg

/-- At most one shallow class. -/
def Almost (p a m D:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^a,∀y<p^a,x≠y → DeepAt p a m D z x ∨ DeepAt p a m D z y

theorem projectAlmost (H:Feasible p m n z) (am:a≤m)
    (E:Almost p a m D z) (S:Short p a D z):Feasible p a (a+D) z:=by
  refine ⟨H.lip,?_⟩
  intro x hx y hy l hl xy xl yl L
  by_cases Y:DeepAt p a m D z y
  · by_cases T:DeepAt p a m D z l
    · exact anchor H am hx hy hl xy xl yl Y T (S x hx y hy) L
    exact anchor H am hl hx hy xl.symm yl.symm xy ((E x hx l hl xl).resolve_right T)
      Y (S l hl x hx) (rotateLine (rotateLine L))
  exact anchor H am hy hl hx yl xy.symm xl.symm ((E y hy l hl yl).resolve_left Y)
    ((E x hx y hy xy).resolve_right Y) (S y hy l hl) (rotateLine L)

#print axioms projectAlmost

end Divide

end Chain

end Torus
