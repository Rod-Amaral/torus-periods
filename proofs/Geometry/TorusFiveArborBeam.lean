import TorusFiveArborFund
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def roomAt (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (r:K):=
    (fund z C p d r - outside z h i p d r)/9

theorem roomAt_le (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (r:K) :
    roomAt z C h i p d r≤3:=by
  have:=low_fund z C p d r
  unfold roomAt;omega

theorem billAt (H:k∈take z h i p d j) (g:d≤B) (cap:Plan z B C) (r:K) (good:r≠0 ∨ d=B):
    outside z h i p d r+
    (∑l:K,∑m:K,power z (addr h i j k) (addr h i l m) d r)≤fund z C p d r:=by
  let f:=fun x:K×K=>addr h i x.1 x.2
  let S:=univ.image f
  let cost:=fun y=>power z (addr h i j k) y d r
  have D:Disjoint (exterior h i) S:=by
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨⟨l,m⟩,_,rfl⟩:=mem_image.mp h2
    exact (mem_filter.mp h1).2 (base h i l m)
  have L:exterior h i∪S⊆range 81:=by
    intro x hx
    rcases mem_union.mp hx with g|g
    · exact (mem_filter.mp g).1
    obtain ⟨⟨l,m⟩,_,rfl⟩:=mem_image.mp g
    exact mem_range.mpr (lt h i l m)
  have Q:=sum_le_sum_of_subset_of_nonneg (f:=cost) L (fun _ _ _=>Nat.zero_le _)
  rw [sum_union D] at Q
  have X:outside z h i p d r≤∑y∈exterior h i,cost y:=sum_le_sum (fun _ t=>exterior_cost H t r)
  have Z:load 4 d r z (addr h i j k)≤fund z C p d r:=by
    rw [account_at cap (lt h i j k) g good ((mem_filter.mp H).2.of_dvd (pow_dvd_pow _ (by omega)))]
    exact (cap.valid (lt h i j k) (approved g good)).1
  apply le_trans _ (Q.trans Z)
  apply Nat.add_le_add X
  unfold S f
  rw [sum_image (inj h i).injOn,Fintype.sum_prod_type]

theorem lineCap (H:k∈part z h i p d j u) (cap:Plan z B C) (r t:K) (g:d≤B) (good:r≠0 ∨ d=B) :
    outside z h i p d r+9*beam (arr z h i p d) j u r+
      power z (addr h i j k) (addr h i j t) d r≤fund z C p d r:=by
  let W:=fun l m=>power z (addr h i j k) (addr h i l m) d r
  have L (l:K) (n:l≠j):9*arr z h i p d l (u+r*(l-j)) ≤ ∑m:K,W l m:=by
    let S:=part z h i p d l (u+r*(l-j))
    calc
      _ =∑_∈S,9:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
      _ ≤∑m∈S,W l m:=sum_le_sum (fun _ h=>ray_cost H n h)
      _ ≤ _:=sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>Nat.zero_le _)
  have D:=billAt (parent H) g cap r good
  have T:W j t≤∑m:K,W j m:=single_le_sum (f:=W j) (fun _ _=>Nat.zero_le _) (mem_univ t)
  obtain ⟨e,A,B,C0⟩:=Group.trio j
  have P:=L _ A.symm
  have Q:=L _ B.symm
  rw [add_sub_cancel_left,mul_one] at P
  rw [sub_right_comm,sub_self,zero_sub,mul_neg,mul_one,←sub_eq_add_neg] at Q
  change outside z h i p d r+(∑l:K,∑m:K,W l m)≤fund z C p d r at D
  conv at D=>lhs;rhs;lhs;rw [e]
  rw [sum_insert (by simp [A,B]),sum_pair C0] at D
  unfold beam
  change _+W j t≤fund z C p d r
  omega



theorem creditAt (cap:Plan z B C) (g:d≤B) (H:ActiveAt z h i p d)
    (r:K) (f:r≠0 ∨ d=B):
    outside z h i p d r+9*roomAt z C h i p d r≤fund z C p d r:=by
  obtain ⟨j,k,A⟩:=H
  have E:=billAt A g cap r f
  unfold roomAt
  omega

#print axioms lineCap

end Torus.Pencil.Fuse.Arbor
