import TorusFiveArborRectPowers
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

theorem Solved.extend {e:ℤ} (hp:p.Prime) (hn:0<n) (G:Room n (q-1)) (Q:0<q)
    (J:Solved 1 n e) (L:e<2*(p:ℤ)) (T:e+2<(p:ℤ)+q) (a:ℕ):Solved (p^a) n e:=by
  induction a with
  | zero=>rwa [pow_zero]
  | succ a ih=>
    rw [pow_succ']
    intro F H P K
    have B:=Nat.le_mul_of_pos_right p (Nat.pow_pos hp.pos (n:=a))
    have M:=Nat.mul_pos hp.pos (Nat.pow_pos hp.pos (n:=a))
    have V (u:Play (p*p^a)):Made 1 n (Slice F u):=by
      apply J _ (H.restrict (by decide:0<1) u) (fun _ _=>P _ _)
      exact (row_mass F u).le.trans ((H.top M P u).trans K)
    obtain ⟨u,j,A⟩:=has_anchor (root_power hp a) H P M hn G Q (by omega) (by omega) V
    exact A.solve (Nat.pow_pos hp.pos) H P (fun D S U Y=>ih D S U (Y.trans K))

theorem compose (C:m.Coprime n) (u:Play m) (g:Play n):
    ∃v:Play (m*n),∀P:Point,hit v P=hit u P*hit g P:=by
  have K (x:ℤ):∃y:ℤ,y≡u.val x [ZMOD m] ∧ y≡g.val x [ZMOD n]:=by
    obtain ⟨z,T,_,L,_⟩:=glue (r:=m) (s:=m) (u:=n) (v:=n)
      ((C.mul_right C).mul_left (C.mul_right C)) (u.val x,0) (g.val x,0)
    exact ⟨_,T,L⟩
  choose w W Z using K
  have M:Local (m*n) w:=by
    intro d D x y E
    have F:=(Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime C).mpr D
    have G:=C.gcd_both d d
    rw [←F,Nat.cast_mul,←Int.modEq_and_modEq_iff_modEq_mul (by simpa using G :
      (↑(d.gcd m):ℤ).natAbs.Coprime (↑(d.gcd n):ℤ).natAbs)]
    have J (l:ℕ) (g:ℤ→ℤ) (A:Local l g) (B:∀z,w z ≡ g z [ZMOD l]):
        w x ≡ w y [ZMOD ↑(d.gcd l)]:=by
      have I:=Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d l)
      exact ((B x).of_dvd I).trans ((A _ (Nat.gcd_dvd_right d l) x y
        (E.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d l)))).trans
          ((B y).of_dvd I).symm)
    exact ⟨J _ _ u.property W,J _ _ g.property Z⟩
  refine ⟨⟨w,M⟩,fun P=>?_⟩
  have B:=pick_mul (f:=fun _:Unit=>P) (V:={()}) C W Z
  have L:=pick_hits u g (fun _:Unit=>P) {()}
  rw [←B,sum_singleton] at L
  rw [←L]
  simp only [hit,pick,card_filter,sum_singleton,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

end Rect

end Torus.Projection.Energy.Fill
