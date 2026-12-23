import TorusFiveArborMixOrtho
namespace Torus.Mirror.Spin.Mixing
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z v w α β : ZMod p} {D:Curve p}

variable {f g:ZMod p→ℤ} {Q:Finset (ZMod p×ZMod p)}

def correlation (f:F→ℤ) (i:F×F):ℤ:=∑x,f x*f (lin i.1 i.2 x)

theorem second (H:∑x,f x=0):∑i,(correlation f i)^2=p*(norm f)^2:=by
  calc
    _ = ∑i:F×F,∑x,∑y,(f x*f y)*(f (lin i.1 i.2 x)*f (lin i.1 i.2 y)):=by
      apply sum_congr rfl
      intro i _
      rw [correlation,pow_two,sum_mul_sum]
      exact sum_congr rfl fun x _=>sum_congr rfl fun y _=>by ring
    _ = ∑x,∑y,(f x*f y)*(if x=y then p*norm f else 0):=by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      exact sum_congr rfl fun y _=>by rw [←mul_sum,orthogonal H]
    _ = _:=by
      simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,←pow_two,←sum_mul]
      change norm f*(p*norm f)=_
      ring

theorem mass (g:F→F) (I:Function.Injective g) (f:F→ℤ):
    ∑x,f x*f (g x)≤norm f:=by
  have E:=sum_mul_sq_le_sq_mul_sq univ f (fun x=>f (g x))
  rw [perm I (fun i=>(f i)^2)] at E
  change _≤norm f*norm f at E
  nlinarith only [E,pos f]

theorem square {ι:Type} (S:Finset ι) (g:ι→ℤ):
    (∑i∈S,g i)^2≤S.card*∑i∈S,(g i)^2:=by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _=>1) g

#print axioms second

end
end Torus.Mirror.Spin.Mixing
