import TorusFiveArborSwapShort
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

omit [Fact p.Prime] in
theorem exact_at (X:x<p^(a+1)) (Y:y<p^(a+1)) (I:x≠y)
    (E:Same p a x y):Exact p a ((y:ℤ)-x):=
  ⟨E,fun D=>I ((mod_nat.mp D).eq_of_lt_of_lt X Y)⟩

omit [Fact p.Prime] in
theorem Low.apart (P:Low p a d z w) (T:Short p (a+1) (d+1) w):Apart p a d z:=by
  intro i X j Y e E G H
  exact T _ X _ Y _ (by omega) G
    ((((P _ Y).sub (P _ X)).of_dvd (pow_dvd_pow _ (by omega:e+(d+1)≤a+d))).dvd_iff.mpr H)

omit [Fact p.Prime] in
theorem Low.same (P:Low p a d z w) (X:x<p^(a+1)) (Y:y<p^(a+1))
    (E:Bundle p a d z x y):Bundle p a d w x y:=
  ⟨E.1,(P _ X).trans (E.2.trans (P _ Y).symm)⟩

omit [Fact p.Prime] in
theorem Meet.nz (X:x<p^(a+1)) (Y:y<p^(a+1))
    (T:Short p (a+1) (d+1) z) (E:Exact p e ((y:ℤ)-x)) (A:e<a+1)
    (M:Meet p d (a+1+d) z S x y):¬(p:ℤ)∣S:=by
  intro U
  apply T _ X _ Y _ A E
  have K:=Int.ModEq.of_dvd (pow_dvd_pow _ (by omega:e+(d+1)≤a+1+d)) M
  apply K.dvd_iff.mpr
  rw [pow_add,mul_comm _ ((y:ℤ)-x),pow_succ]
  exact mul_dvd_mul E.1 (mul_dvd_mul_left _ U)

omit [Fact p.Prime] in
theorem Meet.replace (E:Same p a x y)
    (M:Meet p d (a+1+d) z S x y) (B:S≡R [ZMOD (p:ℤ)]):Meet p d (a+1+d) z R x y:=
  Int.ModEq.trans M (slope_change E B)

theorem Meet.extend (M:Meet p d (a+d) z S x y)
    (E:Exact p e ((y:ℤ)-x)) (A:e<a):
    ∃R,Meet p d (a+1+d) z R x y ∧ R≡S [ZMOD (p:ℤ)]:=by
  have G:(p:ℤ)^(e+d)∣z y-z x:=by
    apply (Int.ModEq.of_dvd (pow_dvd_pow _ (by omega:e+d≤a+d)) M).dvd_iff.mpr
    rw [pow_add,mul_comm _ ((y:ℤ)-x)]
    exact mul_dvd_mul E.1 (dvd_mul_right _ _)
  obtain ⟨R,H⟩:=solve E G (a+1+d)
  refine ⟨R,H,?_⟩
  have K:=(Int.ModEq.of_dvd (pow_dvd_pow _ (by omega:a+d≤a+1+d)) H).symm.trans M
  have B:=Int.modEq_iff_dvd.mp K
  rw [←sub_mul,←mul_sub] at B
  have D:=remove E ((pow_dvd_pow _ (by omega:d+1+e≤a+d)).trans B)
  rw [pow_succ,Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at D
  exact Int.modEq_iff_dvd.mpr D

theorem excluded (H:Feasible p (a+1) (a+1+(d+1)) z)
    (X:x<p^(a+1)) (Y:y<p^(a+1)) (I:x≠y) (E:Same p a x y)
    (M:Meet p d (a+1+d) z S x y) (R:Outer p a d z x T):¬T≡S [ZMOD (p:ℤ)]:=by
  intro K
  obtain ⟨o,O,N,V⟩:=R
  obtain ⟨e,A,B⟩:=order_below N
  obtain ⟨U,P,Q⟩:=V.extend B A
  have J:x≠o:=by rintro rfl;exact N (by simp [Same])
  have L:y≠o:=by rintro rfl;exact N E
  exact H.free _ X _ Y _ O I J L ((M.replace E (Q.trans K).symm).line P)

end Switch

end Torus.Compression.Repair.Prune
