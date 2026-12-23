import TorusFiveArborWGrid
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {f g h:Polynomial (ZMod p)} {x y:ι→ZMod p} {s:Finset ι} {t c:ZMod p}


def sliceAt (s:Finset ι) (x y:ι→F) (t:F):Poly := ∏u∈s,(X-C (t*y u-x u))

theorem one_less {v:F} (D:(X-C c)^(a+1)∣(X-C v)*f) : (X-C c)^a∣f:=by
  by_cases K:f=0
  · rw [K];exact dvd_zero _
  have B:=(le_rootMultiplicity_iff (mul_ne_zero (X_sub_C_ne_zero v) K)).mpr D
  rw [rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero v) K)] at B
  have E:rootMultiplicity c (X-C v)≤1:=by
    have H:=single_le_sum (f:=fun z=>rootMultiplicity z (X-C v)) (fun _ _=>Nat.zero_le _)
      (mem_univ c)
    exact H.trans ((roots_le _).trans_eq (natDegree_X_sub_C v))
  exact (le_rootMultiplicity_iff K).mp (by omega)

theorem grid (H:∀c:F,(X-C c)^(i+b)∣f*sliceAt s x y t) (n:ℕ) :
    (X-C t)^b∣scanPoly i n s x y f :=by
  induction s using Finset.induction_on generalizing f b with
  | empty=>
    cases b with
    | zero=>simp
    | succ b=>
      have B:∀c:F,(X-C c)^(i+1)∣f:=by
        intro c
        apply dvd_trans (pow_dvd_pow _ (by omega:i+1≤ i+(b+1)))
        simpa [sliceAt] using H c
      simp [scanPoly,read_kill B]
  | @insert u s U ih=>
    rw [at_row U x y i n f t]
    cases b with
    | zero=>simp
    | succ b=>
      have K:∀c:F,(X-C c)^(i+(b+1))∣(X-C (t*y u-x u))*(f*sliceAt s x y t):=by
        intro c
        simpa only [sliceAt,prod_insert U,mul_left_comm f] using H c
      apply dvd_sub
      · apply ih
        intro c
        rw [mul_comm f,mul_assoc]
        exact K c
      have L:∀c:F,(X-C c)^(i+b)∣f*sliceAt s x y t:=fun c=>one_less (K c)
      rw [pow_succ',mul_comm (C _),mul_assoc]
      exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right (ih L) _)

end
end Torus.Projection.Energy.Wronski
