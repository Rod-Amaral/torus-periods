import TorusFiveWaveEnergy
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

omit [Fintype I] in
theorem per_slope (V:Finset I) (f:I→Point) (t:Option P) :
    ∑ c:P, (ray f V (t,c)).card^2 = ∑ i ∈ V, (V.filter fun j =>
      offset t (f j)=offset t (f i)).card := by
  let w (c:P) := (V.filter fun j => offset t (f j)=c).card
  have E := sum_fiberwise_of_maps_to' (g:=fun j => offset t (f j)) (s:=V) (t:=univ)
    (fun _ _ => mem_univ _) w
  simp only [sum_const,smul_eq_mul] at E
  simpa only [ray,w,sq] using E

omit [Fintype I] in
theorem per_pair (f:I→Point) (i j:I) :
    ∑ t:Option P, (if offset t (f j)=offset t (f i) then 1 else 0 : ℕ) ≤
      1+p*(if xy p (f j)=xy p (f i) then 1 else 0) := by
  split
  next =>
    exact (sum_le_sum (s:=univ) (fun t _ => show
      (if offset t (f j)=offset t (f i) then 1 else 0 : ℕ) ≤ 1 by split <;> omega)).trans
      (by simp [ZMod.card,add_comm])
  next ne =>
    simp only [mul_zero,add_zero,sum_boole,Nat.cast_id]
    exact card_le_one.mpr fun t ht s hs => by
      by_contra v
      exact ne (pin v (mem_filter.mp ht).2 (mem_filter.mp hs).2)

theorem per_anchor (V:Finset I) (f:I→Point) (i:I) :
    ∑ t:Option P, (V.filter fun j => offset t (f j)=offset t (f i)).card ≤
    V.card + p*copies p f i := by
  simp only [card_filter]
  rw [sum_comm]
  apply (sum_le_sum (s:=V) fun j _ => per_pair (p:=p) f i j).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,←mul_sum,sum_boole,Nat.cast_id]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_le_card
    (filter_subset_filter _ (subset_univ V)))) _

theorem second (p:ℕ) [Fact p.Prime] (V:Finset I) (f:I→Point) :
    ∑ L:Option (ZMod p) × ZMod p, (ray f V L).card^2 ≤
    V.card^2 + p*∑ i∈V, copies p f i := by
  rw [Fintype.sum_prod_type]
  simp only [per_slope]
  rw [sum_comm]
  apply (sum_le_sum (s:=V) fun i _ => per_anchor (p:=p) V f i).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,sq]

#print axioms second
end Torus.Bridge
