import TorusFiveArborTangentWeight
namespace Torus.Chain.Canopy.Tangent
open Finset Torus.Tree
open scoped Classical
variable {p a t j m k s n : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {U V : Finset (ZMod p)} {x y i : ZMod p} {f : ZMod p → ZMod p}
variable {A : Finset (ZMod p × ZMod p)}
noncomputable section

def directions (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  slopes p ×ˢ univ

def size (A : Finset (F × F)) (l : F × F) := weight A (bias l.1) l.2
def columns (A : Finset (F × F)) (x : F) := weight A Prod.fst x
def rows (A : Finset (F × F)) (x : F) := weight A Prod.snd x
def singles (A : Finset (F × F)) := (directions p).filter (fun l => size A l = 1)

theorem direction_count (p : ℕ) [Fact p.Prime] :
    (#(directions p):ℚ)=((p:ℚ)-1)*p := by
  rw [directions,card_product,card_univ,ZMod.card,Nat.cast_mul,slopes_count]

theorem sum_size (A : Finset (F × F)) :
    ∑ l ∈ directions p, size A l = ((p:ℚ)-1)*A.card := by
  rw [directions,sum_product]
  simp only [size,weight_total,sum_const,nsmul_eq_mul,slopes_count]

theorem second (A : Finset (F × F)) :
    (∑ l ∈ directions p, (size A l)^2) + (∑ x, (columns A x)^2) +
      (∑ y, (rows A y)^2) = (A.card:ℚ)^2 + A.card*p := by
  rw [directions,sum_product]
  simp only [size,columns,rows,weight_sq]
  rw [sum_comm (s:=slopes p),←sum_add_distrib,←sum_add_distrib]
  calc
    _ = ∑ u ∈ A, ∑ v ∈ A, (1 + if v = u then (p:ℚ) else 0) := by
      apply sum_congr rfl
      intro u _
      rw [sum_comm (s:=slopes p),←sum_add_distrib,←sum_add_distrib]
      exact sum_congr rfl (fun v _ => pair_cost u v)
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,mul_one]
      rw [sum_congr rfl (g:=fun _ => (p:ℚ)) (fun u U =>
        ite_eq_left U),sum_const,nsmul_eq_mul,sq]

theorem one_sum (A : Finset (F × F)) (k : ℕ) :
    ∑ l ∈ singles A, (size A l)^k = (singles A).card := by
  have E (l) (L : l ∈ singles A) : (size A l)^k = 1 := by
    rw [(mem_filter.mp L).2,one_pow]
  rw [sum_congr rfl E]
  simp

theorem residual (A : Finset (F × F)) :
    (((p:ℚ)-1)*A.card-(singles A).card)^2 ≤
    (((p:ℚ)-1)*p-(singles A).card)*((∑ l ∈ directions p,(size A l)^2)-(singles A).card) := by
  let R := directions p \ singles A
  have L : singles A ⊆ directions p := filter_subset _ _
  have K : (∑ l ∈ R, size A l)^2 ≤ (R.card:ℚ)*∑ l ∈ R,(size A l)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq R (fun _ => 1) (size A)
  have D (k : ℕ) : ∑ l ∈ R, (size A l)^k =
      (∑ l ∈ directions p,(size A l)^k)-(singles A).card := by
    rw [eq_sub_iff_add_eq,←one_sum A k]
    exact sum_sdiff L
  have W := D 1
  simp only [pow_one] at W
  rw [W,sum_size,D 2,show R.card = _ from card_sdiff_of_subset L,
    Nat.cast_sub (card_le_card L),direction_count] at K
  exact K

#print axioms second
#print axioms residual
end
end Torus.Chain.Canopy.Tangent
