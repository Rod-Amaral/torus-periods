import TorusFiveArborCrossAll
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

abbrev Play (m:ℕ):={u:ℤ→ℤ // Local m u}

def fixed (m:ℕ) (x:ℤ):Play m:=⟨fun _=>x,fun _ _ _ _ _=>.refl _⟩
def drift (u:Play m) (x:ℤ):Play m:=
  ⟨fun y=>u.val y+x,fun d D y z G=>(u.property d D y z G).add_right _⟩

noncomputable def hit (u:Play m) (A:Point):ℤ:=
  if A.1≡u.val A.2 [ZMOD m] then 1 else 0

def digit (p:ℕ) (x:ℤ):ℕ:=(x%p).toNat

theorem digit_lt (hp:0<p) (x:ℤ):digit p x<p:=by
  unfold digit
  have:=Int.emod_lt_of_pos x (show (0:ℤ)<p by omega)
  omega

theorem digit_mod (hp:0<p) (x:ℤ):↑(digit p x)=x%(p:ℤ):=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem digit_eq (hp:0<p) (x y:ℤ):
    digit p x=digit p y ↔ x≡y [ZMOD p]:=by
  rw [←Int.natCast_inj,digit_mod hp,digit_mod hp]
  exact Iff.rfl

theorem digit_self (H:i<p):digit p i=i:=by
  rw [digit,Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem digit_plus (H:i<p) (y:ℤ):digit p (i+p*y)=i:=by
  simp only [digit,Int.add_mul_emod_self_left]
  exact digit_self H

theorem offset (H:i<p) (y:ℤ):((i:ℤ)+p*y)/p=y:=by
  rw [Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

theorem break_digit (hp:0<p) (x:ℤ):x=↑(digit p x)+p*(x/p):=by
  rw [digit_mod hp,Int.emod_add_mul_ediv]

theorem split_test (hp:0<p) (A B:ℤ) :
    A≡B [ZMOD ↑(p*m:ℕ)] ↔ digit p A=digit p B ∧ A/p≡B/p [ZMOD m]:=by
  by_cases D:digit p A=digit p B
  · have R:B-A=p*(B/p-A/p):=by
      linear_combination break_digit hp B - break_digit hp A -
        congrArg (fun u:ℕ=>(u:ℤ)) D
    rw [and_iff_right D,Int.modEq_iff_dvd,Int.modEq_iff_dvd,Int.natCast_mul,R,
      Int.mul_dvd_mul_iff_left (by omega)]
  constructor
  · exact fun E=>False.elim (D ((digit_eq hp A B).mpr
      (E.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)))))
  exact fun E=>False.elim (D E.1)

theorem one_sum (hm:0<m) (A:Point) (u:Play m):
    ∑i∈range m,hit (drift u i) A=1:=by
  let j:=digit m (A.1-u.val A.2)
  have Q (i:ℕ) (I:i∈range m):hit (drift u i) A=if j=i then 1 else 0:=by
    have H:j=i ↔ A.1≡u.val A.2+i [ZMOD m]:=by
      unfold j
      conv => lhs; rhs; rw [←digit_self (mem_range.mp I)]
      rw [digit_eq hm,Int.modEq_iff_dvd,Int.modEq_iff_dvd]
      ring_nf
    simp only [hit,drift,H]
    rfl
  rw [sum_congr rfl Q]
  simp only [sum_ite_eq,mem_range,ite_eq_left (show j<m from digit_lt hm _)]

end Rect

end Torus.Projection.Energy.Fill
