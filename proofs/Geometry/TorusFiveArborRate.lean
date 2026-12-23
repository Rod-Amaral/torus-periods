import TorusFiveArborAvail
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def rate (B d n:ℕ) := if d=B then terminalRate n else n

theorem terminalMono (m n:ℕ) (H:m≤n):terminalRate m≤terminalRate n:=by
  unfold terminalRate;split_ifs <;> omega
theorem rateMono (B d:ℕ) {m n:ℕ} (H:m≤n):rate B d m≤rate B d n:=by
  unfold rate;split
  · exact terminalMono _ _ H
  exact H

theorem reserve_bound {R:K→ℕ} (cap:Plan z B C)
    (H:Cells (arr z h i p B) R) (V:ActiveAt z h i p B):
    paid z C p (B+1)+outside z h i p B 0+
      9*terminalRate (Demand R (roomAt z C h i p B 1) (roomAt z C h i p B 2))≤297:=by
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
  have W:=terminal_reserve X Y Z (T 0) (T 1) (T 2) (H0.mpr ⟨true,true,true,G⟩)
  change terminalRate (Demand (mark a b c) (L 1) (L 2))≤L 0 at W
  have T0:=creditAt cap le_rfl V 0 (.inr rfl)
  obtain ⟨j,k,e⟩:=V
  have E:=finish_paid cap (lt h i j k) (mem_filter.mp e).2
  unfold L at W
  omega

theorem any_after {R:K→ℕ} (cap:Plan z B C) (g:d≤B) (H:Cells (arr z h i p d) R)
    (V:ActiveAt z h i p d):
    paid z C p (d+1)+outside z h i p d 0+
      9*rate B d (Demand R (roomAt z C h i p d 1) (roomAt z C h i p d 2))≤297:=by
  unfold rate
  split
  next e=>subst d;exact reserve_bound cap H V
  exact after cap (by omega) H V

theorem priceToEnd (cap:Plan z B C) (g:d+1≤B) (h i:K) (p:ℤ) (u:K)
    (V:0<points (nextType z C h i p d u)) :
    let q:=addDigit p d u
    paid z C q (d+2)+outside z h i q (d+1) 0+
      9*rate B (d+1) (ask (nextType z C h i p d u) (roomAt z C h i q (d+1) 1) (roomAt z C h i q (d+1) 2))≤297:=by
  intro q
  rw [nextSize] at V
  have E:ActiveAt z h i q (d+1):=(active _ _ _ _ _).mpr V
  obtain ⟨S,P⟩:=gather cap h i q (by omega : d≤B)
  have D:=any_after cap g P E
  have J:=refines (p:=p) (u:=u) cap (by omega : d≤B) P
  have U (r:K):roomAt z C h i q (d+1) r≤3:=roomAt_le _ _ _ _ _ _ _
  have W:=rateMono B (d+1) (decrease J (U 1) (U 2)).2
  rw [quoteAt _ _ _ _ _ _ _ (U 1) (U 2)]
  rw [show d+1+1=d+2 from rfl] at D
  omega


#print axioms priceToEnd

end Torus.Pencil.Fuse.Arbor
