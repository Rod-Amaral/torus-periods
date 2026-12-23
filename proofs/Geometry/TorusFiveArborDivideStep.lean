import TorusFiveArborDivideSlope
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

theorem residue (p m:ℕ) [Fact p.Prime] (X:ℤ):∃x<p^m,(x:ℤ)≡X [ZMOD (p:ℤ)^m]:=by
  refine ⟨(X:ZMod (p^m)).val,(X:ZMod (p^m)).val_lt,?_⟩
  rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem improve (E:Deep p a m D z) (L:Adjustable p a D U V)
    (hx:x<p^m) (hi:a≤ i) (im:i≤m)
    (A:(x:ℤ)≡X+R*U [ZMOD (p:ℤ)^i])
    (B:(p:ℤ)*z x≡Y+R*V [ZMOD (p:ℤ)^(i+D)]):
    ∃y<p^m,∃s:ℤ,(x:ℤ)≡y [ZMOD (p:ℤ)^i] ∧ (y:ℤ)≡X+s*U [ZMOD (p:ℤ)^m] ∧
      (p:ℤ)*z y≡Y+s*V [ZMOD (p:ℤ)^(i+D+1)]:=by
  obtain ⟨r,H,W⟩:=L i hi _ (Int.modEq_iff_dvd.mp B.symm) (i+D+1)
  obtain ⟨y,hy,Fy⟩:=residue p m (X+(R+r)*U)
  have C:(x:ℤ)≡y [ZMOD (p:ℤ)^i]:=by
    apply A.trans
    apply Int.ModEq.trans _ (Fy.of_dvd (pow_dvd_pow _ im)).symm
    rw [add_mul,←add_assoc X]
    simpa only [add_zero] using (Int.modEq_zero_iff_dvd.mpr H).symm.add_left (X+R*U)
  refine ⟨y,hy,R+r,C,Fy,?_⟩
  have K:(p:ℤ)*z x≡p*z y [ZMOD (p:ℤ)^(i+D+1)]:=by
    rw [Int.modEq_iff_dvd,pow_succ',←mul_sub]
    exact mul_dvd_mul_left _ (E _ hx _ hy i hi (Int.modEq_iff_dvd.mp C))
  apply K.symm.trans
  rw [add_mul,←add_assoc]
  simpa only [add_sub_cancel] using W.symm.add_left (Y+R*V)

theorem iterate (E:Deep p a m D z) (L:Adjustable p a D U V) (am:a≤m)
    (hx:x<p^a) (A:(x:ℤ)≡X+R*U [ZMOD (p:ℤ)^a])
    (B:(p:ℤ)*z x≡Y+R*V [ZMOD (p:ℤ)^(a+D)]) (k:ℕ):
    ∃y<p^m,∃s:ℤ,(x:ℤ)≡y [ZMOD (p:ℤ)^a] ∧ (y:ℤ)≡X+s*U [ZMOD (p:ℤ)^(min (a+k) m)] ∧
      (p:ℤ)*z y≡Y+s*V [ZMOD (p:ℤ)^(a+k+D)]:=by
  induction k with
  | zero=>exact ⟨x,hx.trans_le (Nat.pow_le_pow_right (prime p).pos am),
      R,Int.ModEq.refl _,by simpa [am] using A,B⟩
  | succ k ih=>
    obtain ⟨y,hy,r,C,Q,T⟩:=ih
    by_cases h:a+k≤m
    · rw [min_eq_left h] at Q
      obtain ⟨l,hl,s,J,K,P⟩:=improve E L hy (by omega) h Q T
      rw [show a+k.succ+D=a+k+D+1 by omega]
      exact ⟨l,hl,s,C.trans (J.of_dvd (pow_dvd_pow _ (by omega))),K.of_dvd
        (pow_dvd_pow _ (min_le_right _ _)),P⟩
    rw [min_eq_right (by omega:m≤a+k)] at Q
    obtain ⟨t,W,S⟩:=L (a+k) (by omega) _ (Int.modEq_iff_dvd.mp T.symm) (a+k.succ+D)
    refine ⟨y,hy,r+t,C,?_,?_⟩
    · rw [min_eq_right (by omega:m≤a+k.succ),add_mul,←add_assoc]
      apply Q.trans
      simpa only [add_zero] using
        (Int.modEq_zero_iff_dvd.mpr ((pow_dvd_pow (p:ℤ) (by omega:m≤a+k)).trans W)).symm.add_left (X+r*U)
    rw [add_mul,←add_assoc Y]
    simpa only [add_sub_cancel] using S.symm.add_left (Y+r*V)

#print axioms improve
#print axioms iterate

end Divide

end Chain

end Torus
