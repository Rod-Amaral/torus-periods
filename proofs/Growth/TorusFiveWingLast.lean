import TorusFiveWingFree
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def Cells (M:Map') (R:K→ℕ):Prop :=
    ∀j,∃a:Letter,Profile M j a ∧ R j=kind a

variable {R S:K→ℕ}

theorem Cells.rows (H:Cells M R):∀j,R j≤5:=by
  intro j
  obtain ⟨a,_,E⟩:=H j
  rw [E]
  exact min_le_left _ _

theorem Cells.names (H:Cells M R):
    ∃a b c:Letter,Profile M 0 a ∧ Profile M 1 b ∧ Profile M 2 c ∧ R=mark a b c:=by
  obtain ⟨a,A,E⟩:=H 0
  obtain ⟨b,B,F⟩:=H 1
  obtain ⟨c,D,G⟩:=H 2
  refine ⟨a,b,c,A,B,D,?_⟩
  funext j
  rcases digits j with rfl|rfl|rfl <;>
    simp [mark,E,F,G,show (2:K)≠0 by decide,show (2:K)≠1 by decide]

theorem pack (cap:FitsSlots 3 4 4 z) (h i:K) (p:ℤ) (g:d≤4):
    ∃R,Cells (arr z h i p (d+1)) R:=by
  choose L H using (fun j=>represent cap h i j p g)
  exact ⟨fun j=>kind (L j),fun j=>⟨L j,H j,rfl⟩⟩

def ActiveAt (z:ℕ→ℤ) (h i:K) (p:ℤ) (d:ℕ):Prop:=
   ∃j k,k∈take z h i p d j

theorem cover_cost (cap:FitsSlots 3 4 4 z) (g:d≤4) (H:ActiveAt z h i p d)
    (r:K) (f:r≠0 ∨ d=4):
    outside z h i p d r+9*left z h i p d r≤27:=by
  obtain ⟨j,k,A⟩:=H
  have E:=claim A g cap r f
  unfold left
  omega

theorem last_price (cap:FitsSlots 3 4 4 z)
    (H:Cells (arr z h i p 4) R) (V:ActiveAt z h i p 4):
    flow z h i p 4+9*Price R≤81:=by
  have I:arr z h i p 4=matrix z h i p:=by
    funext j u
    simp only [arr,part,take,addDigit,matrix,lastSet]
    norm_num
  rw [I] at H
  obtain ⟨a,b,c,A,B,D,rfl⟩:=H.names
  let L r:=left z h i p 4 r
  let T r:Fin 4:=⟨L r,by unfold L left;omega⟩
  have G:=Envelope.required (Envelope.admissible cap h i p) A B D
  let X:Type6:=⟨kind a,Nat.lt_succ_iff.mpr (min_le_left _ _)⟩
  let Y:Type6:=⟨kind b,Nat.lt_succ_iff.mpr (min_le_left _ _)⟩
  let Z:Type6:=⟨kind c,Nat.lt_succ_iff.mpr (min_le_left _ _)⟩
  have P:low3 (L 0) (L 1) (L 2)≤mid3 (L 0) (L 1) (L 2):=by unfold mid3 low3 high3;omega
  have Q:mid3 (L 0) (L 1) (L 2)≤high3 (L 0) (L 1) (L 2):=by unfold mid3 low3 high3;omega
  have J:high3 (L 0) (L 1) (L 2)≤3:=by unfold high3 L left;omega
  have C:=pareto X Y Z ⟨_,Nat.lt_succ_iff.mpr (P.trans (Q.trans J))⟩
    ⟨_,Nat.lt_succ_iff.mpr (Q.trans J)⟩ ⟨_,Nat.lt_succ_iff.mpr J⟩ P Q
  have W:=base_case X Y Z (T 0) (T 1) (T 2) (C.mpr ⟨true,true,true,G⟩)
  change cost (kind a) (kind b) (kind c) ≤
    left z h i p 4 0 + left z h i p 4 1 + left z h i p 4 2 at W
  have E:=distribute_sum z h i p (by decide:0<4)
  have f (r:K):=cover_cost cap le_rfl V r (.inr rfl)
  have f0:=f 0
  have f1:=f 1
  have f2:=f 2
  change flow z h i p 4+9*cost (kind a) (kind b) (kind c)≤81
  omega

#print axioms last_price

end Torus.Pencil.Fuse.Wing
