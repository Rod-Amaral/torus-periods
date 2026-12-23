import TorusFiveWingGranular
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem relaxed (cap:FitsSlots 3 4 4 z) (g:d≤4) {S:K→ℕ}
    (H:Cells (arr z h i (addDigit p d u) (d+1)) S)
    (X:left z h i p d 1≤x) (Y:left z h i p d 2≤y) (A:x≤3) (B:y≤3):
    Refines (shapes (arr z h i p d) x y u) S:=by
  intro j
  have P:arr z h i p d j u≤3:=(card_le_univ _).trans (ZMod.card 3).le
  obtain ⟨a,V,D⟩:=H j
  have W:=priced (d:=d) (p:=p) cap g V
  have L:spaceAt z h i p d u j≤holes (arr z h i p d) x y j u:=by
    unfold spaceAt holes
    split_ifs <;> omega
  refine ⟨small _ _ P,H.rows j,?_⟩
  rw [D]
  apply Envelope.picks _ _ _ _ P
  unfold Eligible alt at W ⊢
  split_ifs at W ⊢ <;> omega

def endCheck (k a b c:ℕ) : Bool:=
   flex k (low3 a b c) (mid3 a b c) (high3 a b c)

theorem final_flex {R S:K→ℕ} (cap:FitsSlots 3 4 4 z) (Q:Refines R S)
    (H:Cells (arr z h i p 4) S):
    endCheck (classOf R) (left z h i p 4 0) (left z h i p 4 1) (left z h i p 4 2)=true:=by
  have I:arr z h i p 4=matrix z h i p:=by
    funext j u
    simp only [arr,part,take,addDigit,matrix,lastSet]
    norm_num
  rw [I] at H
  obtain ⟨a,b,c,A,B,D,rfl⟩:=H.names
  let L r:=left z h i p 4 r
  let T (j:K):Type6:=⟨R j,Nat.lt_succ_iff.mpr (Q j).1⟩
  have G:=Envelope.required (Envelope.admissible cap h i p) A B D
  have P:low3 (L 0) (L 1) (L 2)≤mid3 (L 0) (L 1) (L 2):=by unfold mid3 low3 high3;omega
  have F:mid3 (L 0) (L 1) (L 2)≤high3 (L 0) (L 1) (L 2):=by unfold mid3 low3 high3;omega
  have J:high3 (L 0) (L 1) (L 2)≤3:=by unfold high3 L left;omega
  have C:=pareto (T 0) (T 1) (T 2) ⟨_,Nat.lt_succ_iff.mpr (P.trans (F.trans J))⟩
    ⟨_,Nat.lt_succ_iff.mpr (F.trans J)⟩ ⟨_,Nat.lt_succ_iff.mpr J⟩ P F
  obtain ⟨v,V⟩:=(Q 0).2.2
  obtain ⟨w,W⟩:=(Q 1).2.2
  obtain ⟨u,U⟩:=(Q 2).2.2
  apply C.mpr
  refine ⟨v,w,u,?_⟩
  change lookup (key (pick (R 0) v) (pick (R 1) w) (pick (R 2) u)) _ _ _=true
  rw [V,W,U]
  exact G

#print axioms final_flex

end Torus.Pencil.Fuse.Wing
