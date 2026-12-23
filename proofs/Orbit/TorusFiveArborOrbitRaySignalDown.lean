import TorusFiveArborOrbitRaySignalBase
namespace Torus.Indicator
open Finset
variable {a b d m n k p q t j r l h s u v T:ℕ}


theorem period_co (C:m.Coprime v):(period m).Coprime v:=by
  apply Nat.coprime_of_dvd
  intro q Q D
  exact Q.coprime_iff_not_dvd.mp (C.of_dvd_left (prime_of_period Q D))

theorem descend (hm:1<m) (hv:0<v) (C:m.Coprime v)
    (H:Repeats (m*v) T):Repeats m (T*v):=by
  have B:IsPeriod m (period m):=⟨period_pos _,fun n hn=>periodic _ n hm hn⟩
  have G:=of_full B
  refine ⟨Nat.mul_pos H.1 hv,fun n hn=>?_⟩
  obtain ⟨x,hx,he⟩:=Nat.chineseRemainder (period_co C) n 1
  let y:=x+n*v*period m
  have L:n≤y:=by
    have :=(Nat.le_mul_of_pos_right n hv).trans (Nat.le_mul_of_pos_right _ B.1)
    exact this.trans (Nat.le_add_left _ _)
  have E:n ≡ y [MOD period m]:=Nat.modEq_add_mul_modulus_iff.mpr hx.symm
  have Y:y ≡ 1 [MOD v]:=by
    unfold y
    rw [mul_right_comm n]
    exact (Nat.modEq_add_mul_modulus_iff.mpr he.symm).symm
  have W:y+T*v ≡ 1 [MOD v]:=(Nat.modEq_add_mul_modulus_iff.mpr Y.symm).symm
  have Q:y.Coprime v:=by rw [Nat.Coprime,Y.gcd_eq,Nat.gcd_one_left]
  have F:(y+T*v).Coprime v:=by rw [Nat.Coprime,W.gcd_eq,Nat.gcd_one_left]
  have A:0<y:=hn.trans_le L
  have X:=(H.shift A v)
  rw [restrict (by omega) (by omega) hv C F,restrict (by omega) A hv C Q] at X
  obtain ⟨k,K⟩:=(Nat.modEq_iff_dvd' L).mp E
  rw [show y=n+period m*k by omega,add_right_comm n,
    G.shift (Nat.add_pos_left hn _) k,G.shift hn k] at X
  exact X

theorem shrink (hm:1<m) (C:m.Coprime v) (ht:0<T)
    (B:IsPeriod m (T*v)):IsPeriod m T:=by
  have D:=(formula_period _ hm).2 _ B
  have F:=(formula_period _ hm).2 (period m) ⟨period_pos _,fun n hn=>periodic _ n hm hn⟩
  have X:=((period_co C).of_dvd_left F).dvd_of_dvd_mul_right D
  exact (setPeriod_iff hm).mp ((period_iff_formula_dvd hm).mpr ⟨ht,X⟩)

end Torus.Indicator
