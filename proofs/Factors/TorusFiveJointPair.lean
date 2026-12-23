import TorusFiveJointRaise
namespace Torus.PairCode
open Digits Interleave
variable {q a k b d h n p r t u j l : ℕ}
variable {A B C : ℕ × ℕ}

theorem Trace.join (hq:q.Prime) (T:Trace q (b+1) A B C) (same:A.1%q=B.1%q)
    (diff:A.1%q≠C.1%q) : common q 1 A B := by
  refine ⟨one_dvd same,?_⟩
  have far : ¬(q:ℤ)^1 ∣ aux q (b+1) C-aux q (b+1) A := by
    rw [pow_one,←Int.modEq_iff_dvd]
    exact fun g => diff (residue_eq hq.pos ((side_start _ _ _).symm.trans (g.trans (side_start _ _ _))))
  apply raise_power (k:=0) hq far (by simp)
  have dv : (q:ℤ) ∣ aux q (b+1) B-aux q (b+1) A := by
    rw [←Int.modEq_iff_dvd]
    exact (side_start _ _ _).trans (by rw [same];exact (side_start _ _ _).symm)
  rw [zero_add,pow_one,show ((B.2:ℤ)-A.2)*(aux q (b+1) C-aux q (b+1) A)=
    (aux q (b+1) B-aux q (b+1) A)*(C.2-A.2) from sub_eq_zero.mp T]
  exact dvd_mul_of_dvd_left dv _

theorem Sheet.force (hq:q.Prime) (odd:2<q) (H:Sheet q a A B C)
    (x:A.1<q^a) (y:B.1<q^a) (ne:A≠B) (low:common q 1 A B)
    (T:A.2=B.2 ∨ Trace q (b+1) A B C) : common q 1 A C := by
  by_contra v
  have more (k:ℕ) (hk:1≤k) : common q k A B := by
    induction k,hk using Nat.le_induction with
    | base => exact low
    | succ k le ih =>
      refine ⟨H.raise hq odd x y ih le v,?_⟩
      rcases T with u|t
      · rw [u];simp
      exact t.raise hq odd ih le v
  have ma := more (a+A.2+B.2+1) (by omega)
  have first := (mod_nat.mp ((pow_dvd_pow _ (by omega : a≤a+A.2+B.2+1)).trans ma.1)).eq_of_lt_of_lt x y
  have hi := (Nat.lt_two_pow_self (n:=a+A.2+B.2+1)).trans_le
    (Nat.pow_le_pow_left hq.two_le _)
  have second := (mod_nat.mp ma.2).eq_of_lt_of_lt (by omega) (by omega)
  exact ne (Prod.ext first second)

theorem no_three (hq:q.Prime) {x y z:ℕ} {u v w:ℤ}
    (hu:u ≡ (x:ℤ)^2 [ZMOD q]) (hv:v ≡ (y:ℤ)^2 [ZMOD q]) (hw:w ≡ (z:ℤ)^2 [ZMOD q])
    (e:(q:ℤ)∣area x y z u v w) (xy:x%q≠y%q) (xz:x%q≠z%q) (yz:y%q≠z%q) : False := by
  have h := (Int.ModEq.mul_left ((y:ℤ)-x) (hw.sub hu)).sub
    ((hv.sub hu).mul_right ((z:ℤ)-x))
  have a := h.dvd_iff.mp e
  have d : (q:ℤ)∣((y:ℤ)-x)*(z-x)*(z-y) := by
    convert a using 1
    ring
  have hp := Nat.prime_iff_prime_int.mp hq
  rw [hp.dvd_mul,hp.dvd_mul,←Int.modEq_iff_dvd,←Int.modEq_iff_dvd,
    ←Int.modEq_iff_dvd,Int.natCast_modEq_iff,Int.natCast_modEq_iff,Int.natCast_modEq_iff] at d
  exact d.elim (fun h => h.elim xy xz) yz

#print axioms Sheet.force
#print axioms no_three
end Torus.PairCode
