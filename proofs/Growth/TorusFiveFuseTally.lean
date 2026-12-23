import TorusFiveFusePair
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

namespace Group
variable (G:Group z a p)

theorem trio : ∀i:K,(univ:Finset K)={i,i+1,i-1} ∧ i≠i+1 ∧ i≠i-1 ∧ i+1≠i-1:=by decide +kernel

theorem bunch (A:Finset K) (pay:K→Bool→ℕ) (rate:ℕ)
    (h:∀l∈A,∀s,rate≤pay l s) (U:Finset K) (sub:A⊆U):
    2*rate*#A≤∑l∈U,∑s:Bool,pay l s:=by
  calc
    _ = ∑_∈A,2*rate:=by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤∑l∈A,∑s:Bool,pay l s:=by
      apply sum_le_sum
      intro l hl
      rw [Fintype.sum_bool,two_mul]
      exact Nat.add_le_add (h l hl _) (h l hl _)
    _ ≤_:=sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)

theorem tally (i j:K) (A B C:Finset K) (pay:ℕ→ℕ) (fee:ℕ)
    (left:∀l∈A,∀s,3≤pay (G.point (i+1) l s))
    (right:∀l∈B,∀s,3≤pay (G.point (i-1) l s))
    (inside:∀l∈C,∀s,9≤pay (G.point i l s))
    (no:j∉C) (own:fee≤pay (G.point i j true)):
    6*(#A + #B)+18*#C+fee≤∑k:K,∑l:K,∑s:Bool,pay (G.point k l s):=by
  obtain ⟨eq,n,m,h⟩:=trio i
  have H:=bunch A _ 3 left _ (subset_univ A)
  have I:=bunch B _ 3 right _ (subset_univ B)
  have J:=bunch C _ 9 inside (univ.erase j) (fun l hl=>
    mem_erase.mpr ⟨by rintro rfl;contradiction,mem_univ _⟩)
  let Y (k l:K):=∑s:Bool,pay (G.point k l s)
  change _ ≤∑k:K,∑l:K,Y k l
  have T:18*#C+fee≤∑l:K,Y i l:=by
    rw [←sum_erase_add _ _ (mem_univ j)]
    apply Nat.add_le_add J
    unfold Y
    rw [Fintype.sum_bool];omega
  change _≤∑l:K,Y (i+1) l at H
  change _≤∑l:K,Y (i-1) l at I
  conv_rhs=>lhs;rw [eq]
  rw [sum_insert (by simp [n,m]),sum_pair h]
  omega

#print axioms tally
end Group

end Torus.Pencil.Fuse
