import TorusFiveEnvOutside
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

open Torus.Tree
variable {p q:ℤ} {z:ℕ→ℤ} {h l m u t:K} {x y:ℕ}

theorem inj (h i:K) :
    Function.Injective (fun x:K×K=>addr h i x.1 x.2):=by
  rintro ⟨j,k⟩ ⟨l,m⟩ H
  have E:=congrArg (fun x:ℕ=>x/3/3) H
  simp only [addr,put_div] at E
  have J:j=l:=by simpa only [put_cast] using congrArg (fun x:ℕ=>(x:K)) E
  have V:=congrArg (fun x:ℕ=>x/3) E
  simp only [put_div] at V
  exact Prod.ext J (ZMod.val_injective 3 V)

theorem reserve (H:k∈lastSet z h i p j u) (cap:FitsSlots 3 4 4 z) (r:K):
    used z h i p r+
    (∑l:K,∑m:K,power z (addr h i j k) (addr h i l m) 4 r)≤27:=by
  let f:=fun x:K×K=>addr h i x.1 x.2
  let S:=univ.image f
  let cost:=fun y=>power z (addr h i j k) y 4 r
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
  have X:used z h i p r≤∑y∈exterior h i,cost y:=sum_le_sum (fun _ t=>off_cost H t r)
  apply le_trans _ (Q.trans (show ∑y∈range 81,cost y≤27 from
    cap.bound _ (lt h i j k) 4 le_rfl _ (Or.inr rfl)))
  apply Nat.add_le_add X
  unfold S f
  rw [sum_image (inj h i).injOn,Fintype.sum_prod_type]

theorem beam_weight (H:k∈lastSet z h i p j u) (n:l≠j)
    (Q:m∈lastSet z h i p l (u+r*(l-j))) :
    9≤power z (addr h i j k) (addr h i l m) 4 r:=by
  obtain ⟨x,hx⟩:=member H
  obtain ⟨y,hy⟩:=member Q
  refine earns (h:=2) (X:=(l.val:ℤ)-j.val+3*m.val-3*k.val)
    (Y:=((u+r*(l-j)).val:ℤ)-u.val+3*y-3*x) (by decide) ?_ ?_ ?_ ?_
  · simp only [addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  · simpa [show (3:K)=0 by decide] using sub_ne_zero.mpr n
  · rw [hy,hx];ring
  · simp [show (3:K)=0 by decide]

theorem line_total (H:k∈lastSet z h i p j u) (cap:FitsSlots 3 4 4 z) (r t:K) :
    used z h i p r+9*beam (matrix z h i p) j u r+
      power z (addr h i j k) (addr h i j t) 4 r≤27:=by
  let W:=fun l m=>power z (addr h i j k) (addr h i l m) 4 r
  have L (l:K) (n:l≠j):9*matrix z h i p l (u+r*(l-j)) ≤ ∑m:K,W l m:=by
    let S:=lastSet z h i p l (u+r*(l-j))
    calc
      _ =∑_∈S,9:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
      _ ≤∑m∈S,W l m:=sum_le_sum (fun _ h=>beam_weight H n h)
      _ ≤ _:=sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>Nat.zero_le _)
  have D:=reserve H cap r
  have T:W j t≤∑m:K,W j m:=single_le_sum (f:=W j) (fun _ _=>Nat.zero_le _) (mem_univ t)
  obtain ⟨e,A,B,C⟩:=Group.trio j
  have P:=L _ A.symm
  have Q:=L _ B.symm
  rw [add_sub_cancel_left,mul_one] at P
  rw [sub_right_comm,sub_self,zero_sub,mul_neg,mul_one,←sub_eq_add_neg] at Q
  change used z h i p r+(∑l:K,∑m:K,W l m)≤27 at D
  conv at D=>lhs;rhs;lhs;rw [e]
  rw [sum_insert (by simp [A,B]),sum_pair C] at D
  unfold beam
  change _+W j t≤27
  omega

#print axioms line_total

end Torus.Pencil.Fuse.Envelope
