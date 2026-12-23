import TorusFiveArborNoFirst
import TorusFiveArborPairedTest
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def pairedPaid (z:ℕ→ℤ) (C:Policy 3) (q:ℤ) (h:K):Prop :=
  pays (columns4 z q h) (columns4 z q (h+1)) (columns4 z q (h-1))
       (fund z C q 4 1) (fund z C q 4 2) 89 (fun _=>4)

theorem matchedCol (H:Plan z B C) (g:4<B) (D:paid z C q 4=208) (V:viewAt z C q h 4):
    encode (columns4 z q h)∈threeOrders 0 9 ∧ pairedPaid z C q h:=by
  unfold viewAt displays at V
  rw [viewCol] at V
  obtain ⟨A,T⟩:=V
  refine ⟨repeatedOrders 0 9 (.inl (orders A)),paid4 H g (by omega) h _ ?_⟩
  intro u U _
  have E:columns4 z q h u=9:=by have:=extreme A u;omega
  exact ⟨by decide,T u E⟩

def restricted (z:ℕ→ℤ) (C:Policy 3) (q:ℤ):Prop:=
   ∀r:K,r≠0 → 3≤fund z C q 4 r ∧ fund z C q 4 r<27

theorem pairedClash (H:Plan z B C) (g:4<B) (D:paid z C q 4=208) (F:restricted z C q)
    (V:viewAt z C q h 5 ∨ viewAt z C q h 4)
    (U:viewAt z C q (h+1) 4) (W:viewAt z C q (h-1) 4):False:=by
  have A:encode (columns4 z q h)∈threeOrders 0 9:=by
    rcases V with V|V
    · unfold viewAt displays at V
      rw [viewCol] at V
      exact repeatedOrders 0 9 (.inl (orders (show arrangementOf (columns4 z q h)=(0,0,9) from V)))
    exact (matchedCol H g D V).1
  obtain ⟨E,Y⟩:=matchedCol H g D U
  obtain ⟨G,Z⟩:=matchedCol H g D W
  obtain ⟨L,R⟩:=F 1 (by decide)
  obtain ⟨J,T⟩:=F 2 (by decide)
  have P:=pairedTest _ A _ E _ G ⟨_,R⟩ ⟨_,T⟩ L J
  rw [decode,decode,decode] at P
  unfold pairedPaid at Y Z
  rw [(by decide:∀i:K,i+1+1=i-1) h,add_sub_cancel_right] at Y
  rw [sub_add_cancel,(by decide:∀i:K,i-1-1=i+1) h] at Z
  exact P Y Z

#print axioms pairedClash

end Torus.Pencil.Fuse.Arbor
