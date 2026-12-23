import TorusFiveArborCollapsePrecision
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

open Genuine

namespace Collapse

open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.PrimeBudget
variable {h j₀ k₀:ℕ}

theorem joint_reduce (hp:p.Prime) (F:Joint (p^(a+1)) f S) (E:Near.Constant p f S):
    Joint (p^a) (Near.reduce p f) S:=by
  intro i I j K d D R
  have B:((f i).2:ZMod p)=(f j).2:=E _ I _ K
  have Y:(f i).2≡(f j).2 [ZMOD ↑(p*d:ℕ)]:=by
    rw [Int.modEq_iff_dvd,Nat.cast_mul,Near.difference B.symm]
    exact mul_dvd_mul_left _ (Int.modEq_iff_dvd.mp R)
  have L:=F _ I _ K _ (show p*d∣p^(a+1) by rw [pow_succ'];exact Nat.mul_dvd_mul_left _ D) Y
  have U:((f i).1:ZMod p)=(f j).1:=(ZMod.intCast_eq_intCast_iff _ _ p).mpr
    (L.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)))
  rw [Int.modEq_iff_dvd,Nat.cast_mul,Near.difference U.symm,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp.ne_zero)] at L
  exact Int.modEq_iff_dvd.mpr L

theorem single_digit (hp:p.Prime) (ha:2≤a) (D:d<edge p a)
    (A:Bound (p^a) 2 f V) (J:2*p^a≤V.card+d) (Z:2<S.card) (T:S⊆V)
    (F:Joint (p^a) f S):Near.Constant p f V:=by
  obtain ⟨u,U,R⟩:=F.interpolate (Nat.pow_pos hp.pos)
  have G:pick (p^a) u f S⊆pick (p^a) u f V:=filter_subset_filter _ T
  rw [R] at G
  exact uniform hp ha D A (by omega) U (Z.trans_le (card_le_card G))

theorem shared (hp:p.Prime) (hk:2≤k) (D:d<edge p k)
    (A:Bound (p^(k+b)) 2 f V) (J:2*p^(k+b)≤V.card+d)
    (Z:2<S.card) (T:S⊆V) (F:Joint (p^(k+b)) f S):
    ∀i∈S,∀j∈S,(p:ℤ)^(b+1)∣(f j).2-(f i).2:=by
  let _:NeZero p:=⟨hp.ne_zero⟩
  induction b generalizing f V with
  | zero=>
    have H:=single_digit hp hk D A J Z T F
    intro i I j K
    rw [pow_one]
    exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (H i (T I) j (T K)))
  | succ b ih=>
    have G:=single_digit hp (by omega) (D.trans_le (monotonic hp (by omega))) A J Z T F
    have H:Near.Constant p f S:=fun i I j K=>G _ (T I) _ (T K)
    have R:Near.Bound (p^(k+b+1)) f V:=A
    intro i I j K
    let x:=Near.lane p f i
    have X:S⊆Near.block p f V x:=by
      intro l L
      have W:=(ZMod.intCast_eq_intCast_iff _ _ p).mp (H l L i I)
      exact mem_filter.mpr ⟨T L,(ZMod.intCast_eq_intCast_iff _ _ _).mpr
        (F l L i I p (dvd_pow_self _ (by omega)) W)⟩
    have O:=R.denseLane hp G x
    rw [←add_assoc] at J
    have C:=ih (R.lane G x) (by omega) X (joint_reduce hp F H) i I j K
    rw [Near.difference (u:=(f j).2) (v:=(f i).2) (p:=p) (H j K i I),pow_succ']
    exact mul_dvd_mul_left _ C

end Collapse


end Crossing

end Torus.Projection.Energy.Fill
