import TorusFiveArborShape
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem lateEdge (H:k∈part z h i p d j u) (Q:l∈part z h i p d j u)
    (n:k≠l) : ∃r,edge z h i j k l d r:=by
  obtain ⟨s,e⟩:=Wing.mem H
  obtain ⟨t,f⟩:=Wing.mem Q
  refine unique_dir (h:=3) (z:=z) (x:=addr h i j k) (y:=addr h i j l) (d:=d)
    (X:=(l.val:ℤ)-k.val) (Y:=t-s) (by decide) ?_ ?_ ?_
  · simp only [addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  · simpa using sub_ne_zero.mpr n.symm
  · rw [e,f,show 3+d=d+2+1 by omega,pow_succ];ring

theorem lateTriple (cap:Plan z B C) (N:arr z h i p B j u=3) (r:K) :
    ∃k∈part z h i p B j u,∃l,edge z h i j k l B r:=by
  have E:part z h i p B j u=univ:=eq_of_subset_of_card_le (subset_univ _)
    (by change _≤arr _ _ _ _ _ _ _;rw [N,tri])
  have X (k:K):k∈part z h i p B j u:=E.symm ▸ mem_univ k
  obtain ⟨a,e⟩:=lateEdge (X 0) (X 1) (by decide)
  obtain ⟨b,f⟩:=lateEdge (X 0) (X 2) (by decide)
  obtain ⟨c,g⟩:=lateEdge (X 1) (X 2) (by decide)
  have U:=separate cap (by decide) e f le_rfl (Or.inr rfl)
  have V:=separate cap (by decide) (flip_edge e) g le_rfl (Or.inr rfl)
  have W:=separate cap (by decide) (flip_edge f) (flip_edge g) le_rfl (Or.inr rfl)
  rcases all_signs a b c r U V W with rfl|rfl|rfl
  · exact ⟨0,X _,1,e⟩
  · exact ⟨0,X _,2,f⟩
  · exact ⟨1,X _,2,g⟩

theorem lateBeam (cap:Plan z B C) (H:k∈part z h i p B j u) (E:edge z h i j k l B r):
    beam (arr z h i p B) j u r=0 ∧ roomAt z C h i p B r=3:=by
  have:=lineCap H cap r l le_rfl (.inr rfl)
  have F:=low_fund z C p B r
  unfold edge at E
  unfold roomAt
  omega

theorem endRows (cap:Plan z B C) (h i:K) (p:ℤ):
    Admits (arr z h i p B) (roomAt z C h i p B):=by
  constructor
  · intro r;exact roomAt_le _ _ _ _ _ _ _
  · intro j u;exact (card_le_univ _).trans (ZMod.card 3).le
  · intro j u H r
    obtain ⟨k,Q⟩:=card_pos.mp H
    have:=lineCap Q cap r k le_rfl (.inr rfl)
    unfold roomAt;omega
  · intro j u H
    obtain ⟨k,K',l,L',n⟩:=one_lt_card.mp H
    obtain ⟨r,R⟩:=lateEdge K' L' n
    exact ⟨r,lateBeam cap K' R⟩
  · intro j u H r
    obtain ⟨k,X,l,Y⟩:=lateTriple cap H r
    exact lateBeam cap X Y


#print axioms endRows

end Torus.Pencil.Fuse.Arbor
