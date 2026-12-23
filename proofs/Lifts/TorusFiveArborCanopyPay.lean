import TorusFiveArborCanopyCell
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

def fee (p j d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x y:ℕ) :=
  ∑ r∈units p, if Exact p j ((y:ℤ)-x) ∧ matchAt p d j r ((y:ℤ)-x) (z y-z x) then p^j else 0

def due (p m j d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ) :=
  ∑ y∈range (p^m),fee p j d z x y

theorem upper (H:Feasible p (a+1) n z) (X:x<p^(a+1)) (d:ℕ) :
    ∑ j∈range (a+1), due p (a+1) j d z x≤(p-1)*p^a := by
  calc
    _=∑ r∈units p,load (a+1) d r z x:=by
      simp only [due,fee,load,wt]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _=>sum_comm
    _≤∑ _r∈units p,p^a:=sum_le_sum fun r R=>load_any H.free X (mem_units.mp R)
    _= _:=by rw [sum_const,smul_eq_mul,units_card]

theorem Safe.forced (Q:Safe p m d z S) (X:x∈S) (Y:y∈level p (j+d) z S x)
    (J:j<m) (N:¬(p:ℤ)^(j+1)∣(y:ℤ)-x) : p^j≤fee p j d z x y := by
  obtain ⟨E,Z⟩:=Q.pair X Y J N
  obtain ⟨r,R,B⟩:=slopeExists E Z
  unfold fee
  have K:=single_le_sum (f:=fun r:ZMod p=>if Exact p j ((y:ℤ)-x) ∧
    matchAt p d j r ((y:ℤ)-x) (z y-z x) then p^j else 0)
    (fun _ _=>Nat.zero_le _) (mem_units.mpr R)
  rwa [ite_eq_left ⟨E,B⟩] at K

theorem step (Q:Safe p (a+1) d z S) (X:x∈S) (L:S⊆range (p^(a+1))) (J:j≤a) :
    p^j*(level p (j+d) z S x).card≤due p (a+1) j d z x+p^a := by
  let T:=level p (j+d) z S x
  let c:=fun y:ℕ=>(p:ℤ)^(j+1)∣(y:ℤ)-x
  have B:T⊆range (p^(a+1)):=(filter_subset _ _).trans L
  have K:p^j*(T.filter (fun y=>¬c y)).card≤due p (a+1) j d z x:=by
    calc
      _=∑ _y∈T.filter (fun y=>¬c y),p^j:= by rw [sum_const,smul_eq_mul,mul_comm]
      _≤∑ y∈T.filter (fun y=>¬c y),fee p j d z x y := sum_le_sum fun _ Y=>
        Q.forced X (mem_filter.mp Y).1 (Nat.lt_succ_of_le J) (mem_filter.mp Y).2
      _≤_:=sum_le_sum_of_subset ((filter_subset _ T).trans B)
  have D:=add_le_add (room J B x) K
  rw [←mul_add,card_filter_add_card_filter_not,add_comm (p^a)] at D
  exact D

end Torus.Chain.Canopy
