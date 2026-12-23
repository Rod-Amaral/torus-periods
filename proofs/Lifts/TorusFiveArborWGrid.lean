import TorusFiveArborWRead
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {f g h:Polynomial (ZMod p)} {x y:ι→ZMod p} {s:Finset ι} {t c:ZMod p}


def factor (x y:ι→F) (u:ι) : Poly := C (x u)-C (y u)*X

def scanPoly (i n:ℕ) (s:Finset ι) (x y:ι→F) (f:Poly) : Poly :=
  ∑B∈s.powerset,C (read i n (f*X^B.card)) * (∏j∈s \ B,factor x y j)

theorem step {u:ι} (U:u∉s) (x y:ι→F) (i n:ℕ) (f:Poly) :
    scanPoly i n (insert u s) x y f =
    scanPoly i n s x y (f*X)+factor x y u*scanPoly i n s x y f :=by
  simp only [scanPoly]
  rw [Finset.sum_powerset_insert U,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro B M
  have K:u∉B:=fun D=>U (mem_powerset.mp M D)
  have L:insert u s \ B = insert u (s \ B):=by ext;simp;grind
  have R:insert u s \ insert u B=s \ B:=by ext;simp;grind
  rw [L,R,prod_insert (fun H=>U (mem_sdiff.mp H).1),card_insert_of_notMem K,
    pow_succ',←mul_assoc]
  ring

theorem affine (i n:ℕ) (s:Finset ι) (x y:ι→F) (f:Poly) (c:F) :
    scanPoly i n s x y (f*(X-C c)) =
    scanPoly i n s x y (f*X)-C c*scanPoly i n s x y f := by
  simp only [scanPoly]
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro B _
  rw [show f*(X-C c)*X^B.card=f*X*X^B.card-C c*(f*X^B.card) by ring,read_sub,map_sub,map_mul]
  ring

theorem at_row {u:ι} (U:u∉s) (x y:ι→F) (i n:ℕ) (f:Poly) (t:F) :
    scanPoly i n (insert u s) x y f =
    scanPoly i n s x y (f*(X-C (t*y u-x u))) -
      C (y u)*(X-C t)*scanPoly i n s x y f :=by
  rw [step U,affine,factor,map_sub,map_mul]
  ring

end
end Torus.Projection.Energy.Wronski
