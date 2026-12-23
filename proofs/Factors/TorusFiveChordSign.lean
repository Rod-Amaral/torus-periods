import TorusFiveChordQuadratic
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

def sign (m:ℕ) (x:F) : ℤ := if x^m=1 then 1 else if x=0 then 0 else -1

theorem sign_range (m:ℕ) (x:F) : -1≤sign m x ∧ sign m x≤1 := by
  unfold sign;split_ifs <;> omega

theorem sign_ns (hp:2<p) (odd:2*m+1=p) (x:F) (h:¬IsSquare x) : sign m x= -1 := by
  have ne:x≠0:=fun e=>h ⟨0,by simp [e]⟩
  have g : -(1:F)≠1:=by
    intro e
    apply two_ne hp
    linear_combination -e
  simp [sign,nonsquare hp odd h,g,ne]

theorem sign_bound (odd:2*m+1=p) (x y:F) :
    sign m x*sign m y + 1 ≤ (if (x*y)^m=1 then 2 else 0)+(if x*y=0 then 1 else 0) := by
  have e (z:F) (ne:z≠0) (g:z^m≠1) : z^m= -1 := by
    have t:(z^m)^2=1:=by rw [←pow_mul,show m*2=p-1 by omega,ZMod.pow_card_sub_one_eq_one ne]
    exact (sq_eq_one_iff.mp t).resolve_left g
  have pm:0<m:=by have:=(Tree.prime p).one_lt;omega
  by_cases a:x=0
  · simp [sign,a,zero_pow pm.ne']
  by_cases b:y=0
  · simp [sign,b,zero_pow pm.ne']
  by_cases s:x^m=1
  · by_cases t:y^m=1
    · simp [sign,mul_pow,s,t,a,b]
    simp [sign,mul_pow,s,t,a,b]
  by_cases t:y^m=1
  · simp [sign,mul_pow,s,t,a,b]
  rw [ite_eq_left (show (x*y)^m=1 by rw [mul_pow,e x a s,e y b t];ring)]
  simp [sign,s,t,a,b]

def corr (m:ℕ) (Q R:P) : ℤ := ∑ x:F,sign m (eval x Q)*sign m (eval x R)

theorem corr_trivial (m:ℕ) (Q R:P) : corr m Q R≤p := by
  have c := sum_le_sum (s:=univ) (fun x (_:x∈(univ:Finset F))=>
    (show sign m (eval x Q)*sign m (eval x R) ≤ 1 by
      unfold sign;split_ifs <;> decide))
  simpa [corr,ZMod.card] using c

#print axioms sign_bound
end
end Torus.Chord
