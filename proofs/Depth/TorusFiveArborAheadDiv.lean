import TorusFiveArborAheadAdvance
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

omit [Fintype I] in
theorem div_digits {i j:I} (hq:q.Prime)
    (E:(f i).2 ≡ (f j).2 [ZMOD (q^b:ℕ)])
    (T:(f i).2 ≡ (f j).2 [ZMOD (q^(b+a):ℕ)]):
    step (q^a) f (q^b:ℕ) i=step (q^a) f (q^b:ℕ) j:=by
  let z:ℤ:=↑(q^b:ℕ)
  have hz:z≠0:=by unfold z; exact_mod_cast pow_ne_zero b hq.ne_zero
  have K:(f j).2-(f i).2=z*((f j).2/z-(f i).2/z):=by
    have X:=Int.emod_add_mul_ediv (f i).2 z
    have Y:=Int.emod_add_mul_ediv (f j).2 z
    rw [show (f i).2%z=(f j).2%z from E] at X
    linear_combination X-Y
  rw [Int.modEq_iff_dvd,pow_add,Nat.cast_mul,K] at T
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  rw [Int.modEq_iff_dvd]
  exact (mul_dvd_mul_iff_left hz).mp T
end Torus.Near
