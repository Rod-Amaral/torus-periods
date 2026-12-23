import TorusFiveArborWSlice
namespace Torus.Projection.Energy.Wronski
open Finset Polynomial
open scoped Classical
noncomputable section
variable {p a b k l d n r m i j : ℕ} [Fact p.Prime] {ι κ:Type}
local notation "F" => ZMod p
local notation "Poly" => Polynomial (ZMod p)


variable {f g h:Polynomial (ZMod p)} {x y:ι→ZMod p} {s:Finset ι} {t c:ZMod p}


def vanish (p i:ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∏c:ZMod p,(X-C c)^(i+1)

theorem basic (i:ℕ) : (vanish p i).Monic ∧ (vanish p i).natDegree=p*(i+1):=by
  have K (s:Finset F) : (∏c∈s,(X-C c)^(i+1)).Monic ∧
      (∏c∈s,(X-C c)^(i+1)).natDegree=s.card*(i+1):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert c s N ih=>
      rw [prod_insert N]
      have B:((X-C c)^(i+1)).Monic:=(monic_X_sub_C _).pow _
      refine ⟨B.mul ih.1,?_⟩
      rw [natDegree_mul B.ne_zero ih.1.ne_zero,natDegree_pow,natDegree_X_sub_C,ih.2,
        card_insert_of_notMem N]
      ring
  simpa only [vanish,card_univ,ZMod.card] using K univ

theorem grid_bound (H:∀c:F,(X-C c)^i∣f) (D:f.natDegree<p*i) : f=0:=by
  by_contra Z
  have K: (∑_c:F,i)≤∑c:F,rootMultiplicity c f:=by
    exact sum_le_sum fun c _=>(le_rootMultiplicity_iff Z).mpr (H c)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul] at K
  exact D.not_ge (K.trans (roots_le f))

def read (i n:ℕ) (f:Poly):F := (f %ₘ vanish p i).coeff n

set_option maxHeartbeats 600000 in
theorem read_kill (H:∀c:F,(X-C c)^(i+1)∣f) (n:ℕ) : read i n f=0:=by
  have Q (c:F) : (X-C c)^(i+1) ∣ f %ₘ vanish p i:=by
    rw [modByMonic_eq_sub_mul_div]
    exact dvd_sub (H c) (dvd_mul_of_dvd_left (dvd_prod_of_mem _ (mem_univ c)) _)
  have D:(f %ₘ vanish p i).natDegree<p*(i+1):=by
    have B:=degree_modByMonic_lt f (basic (p:=p) i).1
    rw [degree_eq_natDegree (basic (p:=p) i).1.ne_zero,(basic (p:=p) i).2] at B
    by_cases U:f %ₘ vanish p i=0
    · rw [U,natDegree_zero]
      exact Nat.mul_pos (Fact.out (p:=p.Prime)).pos (Nat.succ_pos i)
    exact (natDegree_lt_iff_degree_lt U).mpr B
  rw [read,grid_bound Q D,coeff_zero]

theorem read_monomial (N:n<p*(i+1)) (K:k≤n) :
    read i n (X^k:Poly)=if n=k then 1 else 0 :=by
  rw [read,(modByMonic_eq_self_iff (basic (p:=p) i).1).mpr,coeff_X_pow]
  rw [degree_X_pow,degree_eq_natDegree (basic (p:=p) i).1.ne_zero,(basic (p:=p) i).2]
  exact_mod_cast K.trans_lt N

theorem read_sub (i n:ℕ) (f g:Poly) (c:F) :
    read i n (f-C c*g)=read i n f-c*read i n g := by
  rw [←smul_eq_C_mul,read,sub_modByMonic,smul_modByMonic,coeff_sub,smul_eq_C_mul,coeff_C_mul]
  rfl

end
end Torus.Projection.Energy.Wronski
