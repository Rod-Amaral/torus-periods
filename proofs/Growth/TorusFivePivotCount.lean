import TorusFiveSpinCheap
namespace Torus.Mirror.Pivot
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}


variable {B:Finset (ZMod p × ZMod p)}
def viewAt (c:F) (v:F × F) := v.1+c*v.2

def energy (B:Finset (F × F)) (c:F) :=
  ∑ v∈B,(B.filter (fun w=>viewAt c w=viewAt c v)).card

theorem spread (B:Finset (F × F)) (c:F) : B.card^2 ≤ (B.image (viewAt c)).card*energy B c:=by
  let v:=viewAt c
  let n (j:F):=(B.filter (fun i=>v i=j)).card
  have P (i:F×F) (h:i∈B) : v i∈B.image v:=mem_image_of_mem _ h
  have a:(∑j∈B.image v,n j)=B.card:=by
    unfold n
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem P]
  have b:(∑j∈B.image v,n j^2)=energy B c:=by
    unfold energy
    change _ = ∑i∈B,n (v i)
    rw [←sum_fiberwise_of_maps_to P (fun i=>n (v i))]
    apply sum_congr rfl
    intro j _
    rw [pow_two]
    calc
      _=∑_i∈B with v _i=j,n j:=by rw [sum_const,smul_eq_mul]
      _=_:=sum_congr rfl (fun i hi=>by rw [(mem_filter.mp hi).2])
  have e:=sum_mul_sq_le_sq_mul_sq (B.image v) (fun _=>1) n
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,a,b] using e

theorem single (v w:F×F) (ne:w≠v) :
    (univ.filter (fun c:F=>viewAt c w=viewAt c v)).card≤1:=by
  refine card_le_one.mpr ?_
  intro a ha b hb
  have A:=(mem_filter.mp ha).2
  have B:=(mem_filter.mp hb).2
  unfold viewAt at A B
  have d:w.2≠v.2:=by
    intro q
    rw [q] at A
    exact ne (Prod.ext (add_right_cancel A) q)
  have f:(a-b)*(w.2-v.2)=0:=by linear_combination A-B
  exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right (sub_ne_zero.mpr d))

theorem total (B:Finset (F×F)) :
    ∑ c:F,energy B c ≤ B.card*(p+B.card):=by
  unfold energy
  rw [sum_comm]
  apply le_trans (b:=∑_∈B,(p+B.card)) _ (by rw [sum_const,smul_eq_mul])
  apply sum_le_sum
  intro v hv
  simp_rw [card_filter]
  rw [sum_comm]
  apply le_trans (b:=∑w∈B,((if w=v then p else 0)+1)) _ (by
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left hv,sum_const,smul_eq_mul,mul_one])
  apply sum_le_sum
  intro w _
  rw [←card_filter]
  split
  · have :=card_le_univ (univ.filter (fun c:F=>viewAt c w=viewAt c v))
    rw [ZMod.card] at this
    omega
  next ne => simpa using single v w ne

#print axioms spread
#print axioms total

end
end Torus.Mirror.Pivot
