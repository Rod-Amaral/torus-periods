import TorusFiveArborRows
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {R:K→ℕ}

theorem finishLast {R:K→ℕ} (cap:Plan z B C) (pos:0<B)
    (H:Cells (arr z h i p B) R) (V:ActiveAt z h i p B):
    flow z h i p B+9*Price R≤81:=by
  obtain ⟨a,b,c,A,Ba,D,rfl⟩:=H.names
  let L r:=roomAt z C h i p B r
  let T r:Fin 4:=⟨L r,Nat.lt_succ_iff.mpr (roomAt_le _ _ _ _ _ _ _)⟩
  have G:=Envelope.required (endRows cap h i p) A Ba D
  let X:Type6:=⟨kind a,Nat.lt_succ_iff.mpr (min_le_left _ _)⟩
  let Y:Type6:=⟨kind b,Nat.lt_succ_iff.mpr (min_le_left _ _)⟩
  let Z:Type6:=⟨kind c,Nat.lt_succ_iff.mpr (min_le_left _ _)⟩
  have P:low3 (L 0) (L 1) (L 2)≤mid3 (L 0) (L 1) (L 2):=by unfold mid3 low3 high3;omega
  have Q:mid3 (L 0) (L 1) (L 2)≤high3 (L 0) (L 1) (L 2):=by unfold mid3 low3 high3;omega
  have J:high3 (L 0) (L 1) (L 2)≤3:=by
    have X:=T 0 |>.isLt
    have Y:=T 1 |>.isLt
    have Z:=T 2 |>.isLt
    change L 0<4 at X
    change L 1<4 at Y
    change L 2<4 at Z
    unfold high3;omega
  have H0:=pareto X Y Z ⟨_,Nat.lt_succ_iff.mpr (P.trans (Q.trans J))⟩
    ⟨_,Nat.lt_succ_iff.mpr (Q.trans J)⟩ ⟨_,Nat.lt_succ_iff.mpr J⟩ P Q
  have W:=base_case X Y Z (T 0) (T 1) (T 2) (H0.mpr ⟨true,true,true,G⟩)
  change Wing.cost (kind a) (kind b) (kind c) ≤
    roomAt z C h i p B 0 + roomAt z C h i p B 1 + roomAt z C h i p B 2 at W
  have E:=distribute_sum z h i p pos
  have f (r:K):=creditAt cap le_rfl V r (.inr rfl)
  have f0:=f 0
  have f1:=f 1
  have f2:=f 2
  have :=low_fund z C p B 0
  have :=low_fund z C p B 1
  have :=low_fund z C p B 2
  change flow z h i p B+9*Wing.cost (kind a) (kind b) (kind c)≤81
  omega

theorem afterLast (cap:Plan z (d+1) C)
    (H:Cells (arr z h i p d) R) (V:ActiveAt z h i p d):
    outside z h i p d 0+
      9*Demand R (roomAt z C h i p d 1) (roomAt z C h i p d 2)≤81:=by
  obtain ⟨u,T,U⟩:=defer cap (by omega) H V
  obtain ⟨S,P⟩:=gather cap h i (addDigit p d u) (by omega : d≤d+1)
  have E:=finishLast cap (by omega) P T
  have J:=U S P
  have L:=next_flow z h i d (keep p d u)
  omega
end Torus.Pencil.Fuse.Arbor
