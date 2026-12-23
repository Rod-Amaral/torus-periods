import TorusFiveWingCharge
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem outside_charge (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (r:K):
    outside z h i p d r=∑a:K,∑b:K,if a=h ∧ b=i then 0 else charge z h i p d r a b:=by
  unfold outside exterior
  rw [sum_filter,total_grid]
  refine sum_congr rfl fun a _=>sum_congr rfl fun b _=>?_
  by_cases e:a=h ∧ b=i
  · simp [address_eq,e]
  simp [address_eq,e,charge]

theorem sum3 (f:K→ℕ) (w:K): (∑t:K,f t)=f w+f (w+1)+f (w-1):=by
  obtain ⟨e,A,B,C⟩:=Group.trio w
  rw [e,sum_insert (by simp [A,B]),sum_pair C,add_assoc]

def farther (z:ℕ→ℤ) (h:K) (p:ℤ) (d:ℕ) (r:K) :=
    strip z (h+1) p d r+strip z (h-1) p d (-r)
def nearer (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (r:K) :=
    tag z h (i+1) p (d+1) r+tag z h (i-1) p (d+1) (-r)

theorem split_cost (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (r:K):
    outside z h i p d r=farther z h p d r+3*nearer z h i p d r:=by
  have E (a:K) (N:a≠h):
      (∑b:K,if a=h ∧ b=i then 0 else charge z h i p d r a b)=strip z a p d (r*(a-h)):=by
    simp [N,first_charge z h i p d r a _ N,strip,bulk,tag]
  have F:(∑b:K,if h=h ∧ b=i then 0 else charge z h i p d r h b)=3*nearer z h i p d r:=by
    obtain ⟨_,A,B,_⟩:=Group.trio i
    rw [sum3 _ i]
    simp [A.symm,B.symm,second_charge z h i p d r _ A.symm,
      second_charge z h i p d r _ B.symm,nearer,sub_right_comm i 1 i,mul_add]
  obtain ⟨_,A,B,_⟩:=Group.trio h
  rw [outside_charge,sum3 _ h,F,E _ A.symm,E _ B.symm]
  simp only [farther,add_sub_cancel_left,sub_right_comm h 1 h,sub_self,zero_sub,mul_one,mul_neg]
  omega

theorem hits_count (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ):
    hits z h i p (d+2)=∑j:K,#(take z h i p d j):=by
  unfold hits take
  apply sum_congr rfl
  intro j _
  rw [card_filter]

theorem tag_count (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ) (u:K):
    tag z h i p (d+2) u=∑j:K,arr z h i p d j u:=by
  unfold tag
  rw [show d+2+1=d+1+2 by omega,hits_count]
  rfl

#print axioms split_cost
#print axioms tag_count

end Torus.Pencil.Fuse.Wing
