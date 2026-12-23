import TorusFiveArborGroupGap
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

omit [Fact p.Prime] in
theorem Group.improve (E:Group p a m d q) (L:Adjustable p a d U V)
    (ah:a≤h) (hm:h<m)
    (A:(q u).1≡X+R*U [ZMOD (p:ℤ)^h])
    (B:(q u).2≡Y+R*V [ZMOD (p:ℤ)^(h+d)]):
    ∃v,∃t:ℤ,(q v).1≡X+t*U [ZMOD (p:ℤ)^(h+1)] ∧
      (q v).2≡Y+t*V [ZMOD (p:ℤ)^(h+1+d)]:=by
  obtain ⟨t,K,W⟩:=L h ah _ (Int.modEq_iff_dvd.mp B.symm) (h+d+1)
  have J:(q u).1≡X+(R+t)*U [ZMOD (p:ℤ)^h]:=by
    apply A.trans
    rw [add_mul,←add_assoc X]
    simpa only [add_zero] using (Int.modEq_zero_iff_dvd.mpr K).symm.add_left (X+R*U)
  obtain ⟨v,Q⟩:=E.covers u _ (J.of_dvd (pow_dvd_pow _ ah))
  have C:=J.trans (Q.of_dvd (pow_dvd_pow _ hm.le)).symm
  refine ⟨v,R+t,Q.of_dvd (pow_dvd_pow _ hm),?_⟩
  rw [show h+1+d=h+d+1 by omega,add_mul,←add_assoc]
  apply (E.stable _ _ _ ah hm C).symm.trans
  simpa only [add_sub_cancel] using W.symm.add_left (Y+R*V)

omit [Fact p.Prime] in
theorem Group.liftAlong (E:Group p a m d q) (am:a≤m) (L:Adjustable p a d U V)
    (Q:(q u).1-A.1≡R*U [ZMOD (p:ℤ)^a])
    (Z:(q u).2-A.2≡R*V [ZMOD (p:ℤ)^(a+d)]) (n:ℕ):
    ∃v,∃t:ℤ,(q v).1-A.1≡t*U [ZMOD (p:ℤ)^m] ∧
      (q v).2-A.2≡t*V [ZMOD (p:ℤ)^n]:=by
  have P (h:ℕ) (I:a≤h) (J:h≤m):
      ∃v,∃t:ℤ,(q v).1≡A.1+t*U [ZMOD (p:ℤ)^h] ∧
        (q v).2≡A.2+t*V [ZMOD (p:ℤ)^(h+d)]:=by
    induction h,I using Nat.le_induction with
    | base=>exact ⟨u,R,by simpa using Q.add_left A.1,by simpa using Z.add_left A.2⟩
    | succ h H ih=>
      obtain ⟨v,t,B,C⟩:=ih (by omega)
      exact E.improve L H J B C
  obtain ⟨v,t,B,C⟩:=P _ am le_rfl
  obtain ⟨r,H,W⟩:=L m am _ (Int.modEq_iff_dvd.mp C.symm) n
  refine ⟨v,t+r,?_,?_⟩
  · rw [add_mul]
    apply Int.ModEq.trans _ ((Int.modEq_zero_iff_dvd.mpr H).symm.add_left (t*U))
    simpa only [add_sub_cancel_left,add_zero] using B.sub_right A.1
  rw [add_mul]
  convert W.symm.add_left (t*V) using 1
  ring

theorem Group.lift (E:Group p a m d q) (am:a≤m) (G:Gap p a d A (q u))
    (Q:(q u).1-A.1≡R*U [ZMOD (p:ℤ)^a])
    (Z:(q u).2-A.2≡R*V [ZMOD (p:ℤ)^(a+d)]) (n:ℕ):
    ∃v,∃t:ℤ,(q v).1-A.1≡t*U [ZMOD (p:ℤ)^m] ∧
      (q v).2-A.2≡t*V [ZMOD (p:ℤ)^n]:=

  E.liftAlong am (G.adjustable Q Z) Q Z n

#print axioms Group.liftAlong
#print axioms Group.lift

end Torus.Compression
