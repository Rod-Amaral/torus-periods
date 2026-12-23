import TorusFiveRankUpper
namespace Torus.Distribution.Rank
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a u x b h s H X P Z U V E L B A R W G:ℕ} {S T:Finset ℕ}

theorem lower_sharp (k:ℕ) : ∃C:ℕ,∃N₀:ℕ,∀N≥N₀,
    (layer (k+2) N).card ≤ C*heightIndex N*(missing (k+2) N).card:=by
  obtain ⟨A,M,v⟩:=sparse (by omega:0<k+2) k
  let u:=16*(k+1)*(k+4)
  have bu:u≤32^u:=Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
  have hu:0<u:=by unfold u;positivity
  refine ⟨upperCost k*lowerCost k u,max M (scaleTop (2*u+1+2*A)),?_⟩
  intro N hn
  obtain ⟨start,more⟩:=max_le_iff.mp hn
  have large:=index_le more
  have big:1<N:=lt_of_lt_of_le (Nat.one_lt_pow (by positivity) (by decide:1<2)) more
  have f:=index_bounds big
  let t:=heightIndex N-u
  have h:t+u=heightIndex N:=by unfold t;omega
  have ht:u<t:=by unfold t;omega
  have pt:0<t:=hu.trans ht
  have hy:43<scaleTop t:=(by decide:43<2^32).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_pow pt))
  have few:2*(spoiled (k+2) (k+2) N).card≤(layer (k+2) N).card:=by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos A)
    rw [←mul_assoc]
    apply (Nat.mul_le_mul_right _ (show (A+1)*2≤heightIndex N by omega)).trans
    exact (v _ start).1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  rw [←h] at f
  have low:=miss_lower hy pt bu f.1 f.2.le
  have high:=layer_upper hu ht f.1 f.2.le few
  apply Nat.le_of_mul_le_mul_left _ (by positivity:0<32^t)
  apply high.trans
  calc
    _ = upperCost k*t*(t^k*N):=by rw [pow_succ];ring
    _ ≤ upperCost k*heightIndex N*(lowerCost k u*32^t*(missing (k+2) N).card):=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) low
    _ = _:=by ring

theorem missed (k d N:ℕ) : missing k N ⊆ exceptional k d N:=by
  intro m hm
  obtain ⟨v,no⟩:=mem_filter.mp hm
  refine mem_filter.mpr ⟨v,fun h=>no ?_⟩
  exact (h.2.2.1 _ (Nat.pow_pos (by have:=h.1;omega:0<m))).mpr dvd_rfl

theorem sharp (hk:2≤k) (hd:0<d) :
    ∃C:ℕ,∃N₀:ℕ,∀N≥N₀, 0<(layer k N).card ∧
      (layer k N).card ≤ C*heightIndex N*(missing k N).card ∧
      (missing k N).card ≤ (exceptional k d N).card ∧
      heightIndex N*(exceptional k d N).card ≤ C*(layer k N).card:=by
  obtain ⟨A,X,v⟩:=quantitative hk hd
  have u:=lower_sharp (k-2)
  rw [Nat.sub_add_cancel hk] at u
  obtain ⟨B,Y,w⟩:=u
  refine ⟨max A B,max X Y,?_⟩
  intro N hn
  obtain ⟨a,b⟩:=max_le_iff.mp hn
  exact ⟨(v _ a).2,(w _ b).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (le_max_right _ _))),card_le_card (missed k d N),
    (v _ a).1.trans (Nat.mul_le_mul_right _ (le_max_left _ _))⟩

#print axioms sharp

end Torus.Distribution.Rank
