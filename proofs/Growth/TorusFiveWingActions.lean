import TorusFiveWingTested
import TorusFiveWingSettled
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def reverseRows (M:Map') (i:K):Map':=fun j=>M (i-j)
variable {v':ℕ}

theorem payable.shift (H:payable M x y v') (i:K):payable (shiftRows M i) x y v':=by
  intro j u
  simpa only [shiftRows,loadMap,beam,add_assoc,add_sub_assoc] using H (i+j) u

theorem asks (k a b:ℕ):ask k a b=ask k b a:=by
  simp only [ask,later,spot,max_comm b a,min_comm b a]

theorem payable.reverse (H:payable M x y v') (i:K):payable (reverseRows M i) y x v':=by
  intro j u G
  obtain ⟨A,B,C⟩:=H (i-j) u G
  have E (r:K):beam (loadMap (reverseRows M i)) j u r=beam (loadMap M) (i-j) u (-r):=by
    simp only [beam,loadMap,reverseRows,sub_neg_eq_add,←sub_eq_add_neg,sub_add_eq_sub_sub,
      sub_sub_eq_add_sub]
    rw [add_comm]
    ring_nf
  rw [E,E,E,neg_zero,show -(1:K)=2 by decide,show -(2:K)=1 by decide,asks]
  exact ⟨B,A,C⟩

theorem reverse_order (M:Map') (i:K):
    trio (encode (M i)) (encode (M (i-1))) (encode (M (i+1)))=reverseRows M i:=by
  funext j
  unfold trio
  rw [decode,decode,decode]
  rcases digits j with rfl|rfl|rfl
  · exact (congrArg M (sub_zero i)).symm
  · rfl
  exact congrArg M ((by decide:∀i:K,i+1=i-2) i)

theorem settlement.shift (H:settlement M v') (i:K):settlement (shiftRows M i) v':=by
  rintro ⟨j,u,G⟩
  obtain ⟨a,b,c,P,Q⟩:=H ⟨i+j,u,G⟩
  refine ⟨a,b,c,P,?_⟩
  intro j u
  simpa only [shiftRows,loadMap,beam,add_assoc,add_sub_assoc] using Q (i+j) u

def arrangementOf (f:K→ℕ):Vec:=
  (low3 (f 0) (f 1) (f 2),mid3 (f 0) (f 1) (f 2),high3 (f 0) (f 1) (f 2))

theorem arrangementOf.order (f:K→ℕ) (v:Vec) (H:arrangementOf f=v):
    ∃i:K,f i=v.1 ∧ ((f (i+1)=v.2.1 ∧ f (i-1)=v.2.2) ∨ (f (i-1)=v.2.1 ∧ f (i+1)=v.2.2)):=by
  have P:encode f∈sixOrders v.1 v.2.1 v.2.2:=by rw [←H];exact ordered _ _ _
  simp only [encode,sixOrders,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at P
  rcases P with A|A|A|A|A|A
  · exact ⟨0,A.1,.inl A.2⟩
  · exact ⟨0,A.1,.inr ⟨A.2.2,A.2.1⟩⟩
  · exact ⟨1,A.2.1,.inr ⟨A.1,A.2.2⟩⟩
  · exact ⟨2,A.2.2,.inl ⟨A.1,A.2.1⟩⟩
  · exact ⟨1,A.2.1,.inl ⟨A.2.2,A.1⟩⟩
  exact ⟨2,A.2.2,.inr ⟨A.2.1,A.1⟩⟩

#print axioms payable.reverse

end Torus.Pencil.Fuse.Wing
