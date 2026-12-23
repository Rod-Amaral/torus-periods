import TorusFiveGridCert

/-! Lift a cap at width 2r by replacing each point with a binary digit graph. -/
namespace Torus.BinaryLift
open Digits

variable {a b t : ℕ} {P : Fin t → Point} {d : Fin t → ℕ}
structure Keys (P : Fin t → Point) (b : ℕ) (d : Fin t → ℕ) : Prop where
  size : ∀ i, d i < 2^(b+2)
  low : ∀ i, (d i:ℤ) ≡ (P i).2 [ZMOD (2:ℤ)^b]
  inj : Function.Injective d
  parity : ∀ i j, d i % 2^(b+1) = d j % 2^(b+1) → (P i).1%2 = (P j).1%2

def tile (P : Fin t → Point) (b : ℕ) (d : Fin t → ℕ) (i : Fin t) (x : Fin (2^a)) : Point :=
  ((P i).1%2+2*(x.val:ℤ), (tagged 2 a (b+2) (d i) x.val).2)

theorem high (ha : 0 < a) : b+2+cost 2 a = b+2*a := by simp only [cost,↓reduceIte];omega

theorem different {i j : Fin t} {x y z : Fin (2^a)}
    (K : Keys P b d) (ha : 0<a) (ne : x≠y)
    (diff : (P i).1%2 ≠ (P j).1%2) :
    ¬Flat ((2:ℤ)^(a+1)) ((2:ℤ)^(b+2*a))
      (tile P b d i x) (tile P b d i y) (tile P b d j z) := by
  have dx : (tile P b d i y).1 - (tile P b d i x).1 = 2*((y.val:ℤ)-x.val) := by
    simp [tile,mul_sub]
  apply exclude (s:=1) (T:=b+1) Nat.prime_two (by omega) (by omega)
  · rw [dx,pow_one];exact dvd_mul_right _ _
  · rw [dx,pow_succ',Nat.cast_ofNat,Int.mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)]
    exact fun e => ne (Fin.ext ((mod_nat.mp e).eq_of_lt_of_lt x.isLt y.isLt))
  · intro h
    have low' (l : Fin t) (v : Fin (2^a)) :
        (tile P b d l v).2 ≡ (d l:ℤ) [ZMOD (2:ℤ)^(b+1)] :=
      low_dvd (pow_dvd_pow _ (by omega : b+1≤b+2))
    have e := (low' i x).symm.trans ((Int.modEq_iff_dvd.mpr h).trans (low' j z))
    change (d i:ℤ) ≡ (d j:ℤ) [ZMOD (↑(2:ℕ):ℤ)^(b+1)] at e
    rw [← Int.natCast_pow,Int.natCast_modEq_iff] at e
    exact diff (K.parity i j e)
  intro k hk lt h
  refine ⟨by omega,?_⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
  rw [dx,pow_succ',Nat.cast_ofNat,Int.mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)] at h
  have c := shared (p:=2) (a:=a) (k:=l) (x:=y.val) (y:=x.val) h
  simp only [tile,tagged,add_sub_add_left_eq_sub, ← mul_sub]
  rw [Nat.cast_ofNat,show l+1+(b+1)=b+2+l by omega,pow_add _ (b+2)]
  exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by simp [stride];omega : l≤stride 2*l)).trans c)

theorem separate (K : Keys P b d) (ha : 0<a) (i j : Fin t) (x y z : Fin (2^a))
    (ne : x≠y) (eqx : i=j → x≠z) (eqy : i=j → y≠z) :
    ¬Flat ((2:ℤ)^(a+1)) ((2:ℤ)^(b+2*a))
      (tile P b d i x) (tile P b d i y) (tile P b d j z) := by
  by_cases e : (P i).1%2 = (P j).1%2
  · intro h
    rw [pow_succ',←high ha,←one_mul ((2:ℤ)^(b+2+cost 2 a))] at h
    have r : Flat ((2:ℤ)^a) ((2:ℤ)^(b+2+cost 2 a))
        (tagged 2 a (b+2) (d i) x.val) (tagged 2 a (b+2) (d i) y.val)
        (tagged 2 a (b+2) (d j) z.val) := by
      apply shrink (by decide : (2:ℤ)≠0) one_ne_zero h <;> simp [tile,tagged,e,mul_sub]
    by_cases ij : i=j
    · subst j
      exact same Nat.prime_two ha x.isLt y.isLt z.isLt (fun h => ne (Fin.ext h))
        (fun h => eqx rfl (Fin.ext h)) (fun h => eqy rfl (Fin.ext h)) r
    exact mixed Nat.prime_two ha x.isLt y.isLt (K.size i) (K.size j)
      (fun h => ne (Fin.ext h)) (K.inj.ne ij) r
  exact different K ha ne e

#print axioms separate
end Torus.BinaryLift
