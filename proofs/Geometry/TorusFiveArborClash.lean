import TorusFiveArborBills
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {f:K→ℕ}
theorem orders {a b c:ℕ} (H:arrangementOf f=(a,b,c)):
    encode f∈sixOrders a b c:=by
  have P:encode f∈sixOrders (arrangementOf f).1 (arrangementOf f).2.1 (arrangementOf f).2.2:=
    ordered _ _ _
  rwa [H] at P

theorem extreme {a b c:ℕ} (H:arrangementOf f=(a,b,c)) (u:K):
    f u=a ∨ f u=b ∨ f u=c:=by
  have T:=orders H
  simp only [encode,sixOrders,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at T
  rcases digits u with rfl|rfl|rfl <;> omega

def paidHeavy (z:ℕ→ℤ) (C:Policy 3) (q:ℤ) (h:K):Prop :=
  pays (columns4 z q h) (columns4 z q (h+1)) (columns4 z q (h-1))
       (fund z C q 4 1) (fund z C q 4 2) 81 heavyCost

theorem viewCol (z:ℕ→ℤ) (C:Policy 3) (q:ℤ) (h:K):
    span (loadMap (layout z C h q 2))=columns4 z q h:=by
  rw [layoutSize]
  exact funext (total_strip _ _ _ _)

theorem bigCol (H:Plan z B C) (g:4<B) (D:paid z C q 4=216) (V:viewAt z C q h 1):
    encode (columns4 z q h)∈threeOrders 9 0 ∧ paidHeavy z C q h:=by
  unfold viewAt displays at V
  rw [viewCol] at V
  obtain ⟨A,T⟩:=V
  refine ⟨repeatedOrders 9 0 (.inr (orders A)),paid4 H g (by omega) h _ ?_⟩
  intro u U _
  have E:columns4 z q h u=9:=by have:=extreme A u;omega
  rw [E]
  exact ⟨by decide,T u E⟩

theorem smallCol (H:Plan z B C) (g:4<B) (D:paid z C q 4=216) (V:viewAt z C q h 2):
    encode (columns4 z q h)∈sixOrders 0 4 5 ∧ paidHeavy z C q h:=by
  unfold viewAt displays at V
  rw [viewCol] at V
  obtain ⟨A,T⟩:=V
  refine ⟨orders A,paid4 H g (by omega) h _ ?_⟩
  intro u U N
  have E:columns4 z q h u=4:=by have:=extreme A u;unfold heavyCost at N;split_ifs at N <;> omega
  rw [E]
  exact ⟨by decide,T u E⟩

theorem clash (H:Plan z B C) (g:4<B) (D:paid z C q 4=216)
    (V:viewAt z C q h 1) (U:viewAt z C q (h+1) 2) (W:viewAt z C q (h-1) 2):False:=by
  obtain ⟨A,X⟩:=bigCol H g D V
  obtain ⟨E,Y⟩:=smallCol H g D U
  obtain ⟨F,Z⟩:=smallCol H g D W
  have P:=heavyTest _ A _ E _ F ⟨_,Nat.lt_succ_iff.mpr (low_fund z C q 4 1)⟩
    ⟨_,Nat.lt_succ_iff.mpr (low_fund z C q 4 2)⟩
  rw [decode,decode,decode] at P
  unfold paidHeavy at Y Z
  rw [(by decide:∀i:K,i+1+1=i-1) h,add_sub_cancel_right] at Y
  rw [sub_add_cancel,(by decide:∀i:K,i-1-1=i+1) h] at Z
  exact P X Y Z

#print axioms clash

end Torus.Pencil.Fuse.Arbor
