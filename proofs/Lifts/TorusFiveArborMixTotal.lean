import TorusFiveArborMixPiece
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ℤ} {Q:Finset (ZMod p×ZMod p)}

theorem total (H:∑x,f x=0) (P:2<p) (U:∀z∈T,delta D z≠0)
    (X:2≤k) (Y:p≤k^4):
    ∑y,score D T f y≤2*(k:ℤ)^3*T.card*norm f:=by
  have E:∑y:F,((pool D T y).card:ℤ)≤(T.card:ℤ)^2:=by exact_mod_cast upper_pool U
  have R:=sum_le_sum (s:=univ) (fun y _=>piece H P U X Y y)
  rw [←sum_mul,←mul_sum] at R
  have L:=square univ (score D T f)
  rw [card_univ,ZMod.card] at L
  have M:0≤norm f:=pos f
  apply le_of_sq_le_sq _ (by positivity)
  have Z:(p:ℤ)≤(k:ℤ)^4:=by exact_mod_cast Y
  refine L.trans ((mul_le_mul Z (R.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left E (by positivity)) (sq_nonneg _)))
    (sum_nonneg fun _ _=>sq_nonneg _) (by positivity)).trans_eq ?_)
  ring

def pair (D:Curve p) (f:F→ℤ) (v w:F):ℤ:=∑x,f x*f (flip D w (flip D v x))

theorem dot (N:delta D v≠0) (f:F→ℤ) (w:F):
    pair D f v w=∑x,f (flip D v x)*f (flip D w x):=by
  rw [pair,←perm (flip_inj N) (fun x=>f x*f (flip D w (flip D v x)))]
  exact sum_congr rfl fun x _=>by rw [flip_twice N]

theorem trivial (N:delta D v≠0) (M:delta D w≠0) (f:F→ℤ):
    pair D f v w≤norm f:=mass _ ((flip_inj M).comp (flip_inj N)) _

#print axioms total

end
end Torus.Mirror.Spin.Mixing
