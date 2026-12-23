import TorusFiveArborGlobeDemand
namespace Torus.Pencil.Fuse.Arbor.Window
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

section
def avail (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (d:ℕ) (r:K):=
    (fund z C p d r - farther z h p d r)/3

def remain (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (d:ℕ):=
    (297-paid z C p (d+1)-farther z h p d 0)/3


theorem sameFund (z:ℕ→ℤ) (C:Policy 3) (d:ℕ) (r:K) (E:p ≡q [ZMOD (3:ℤ)^(d+1)]):
    fund z C p d r=fund z C q d r:=by
  simp only [fund,show ∀ x:ℕ,z x ≡p [ZMOD (3:ℤ)^(d+1)] ↔ z x ≡q [ZMOD (3:ℤ)^(d+1)] from
    fun _=>⟨fun U=>U.trans E,fun U=>U.trans E.symm⟩]

theorem fresh (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (d:ℕ) (r u:K) :
    fund z C (augment p (d+1) u) d r=fund z C p d r:=by
  apply sameFund
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-u.val,?_⟩
  unfold augment
  ring

theorem nextRoom (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (u r:K):
    roomAt z C h i (augment p (d+1) u) d r=
    slack (avail z C h p d r) (beam (counts z h p (d+1)) i u r):=by
  unfold roomAt avail slack
  rw [fresh,at_digit]
  omega

theorem availableBeam (cap:Plan z B C) (g:d≤B) (r:K) (nr:r≠0)
    (E:ActiveAt z h i (augment p (d+1) u) d):
    beam (counts z h p (d+1)) i u r≤avail z C h p d r ∧
    farther z h p d r+3*avail z C h p d r≤fund z C p d r:=by
  have P:=creditAt cap g E r (.inl nr)
  rw [at_digit,fresh] at P
  unfold avail
  omega

theorem nine (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (d:ℕ) (r:K):
    avail z C h p d r≤9:=by
  have:=low_fund z C p d r
  unfold avail
  omega
end

section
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
end

section
variable {R:K→ℕ}

theorem priceLast (cap:Plan z (d+2) C) (h i:K) (p:ℤ) (u:K)
    (V:0<points (nextType z C h i p d u)) :
    let q:=addDigit p d u
    outside z h i q (d+1) 0+
      9*ask (nextType z C h i p d u) (roomAt z C h i q (d+1) 1) (roomAt z C h i q (d+1) 2)≤81:=by
  intro q
  rw [nextSize] at V
  have E:ActiveAt z h i q (d+1):=(active _ _ _ _ _).mpr V
  obtain ⟨S,P⟩:=gather cap h i q (by omega : d≤d+2)
  have D:=afterLast cap P E
  have J:=refines (p:=p) (u:=u) cap (by omega : d≤d+2) P
  have U (r:K):roomAt z C h i q (d+1) r≤3:=roomAt_le _ _ _ _ _ _ _
  have W:=(decrease J (U 1) (U 2)).2
  rw [quoteAt _ _ _ _ _ _ _ (U 1) (U 2)]
  omega
end

section
variable {R:K→ℕ}

theorem lastRow (cap:Plan z (d+2) C) (h:K) (p:ℤ) :
    fitsRow (layout z C h p d)
      (avail z C h p (d+1) 1) (avail z C h p (d+1) 2) 27 id:=by
  intro i u H
  have E:ActiveAt z h i (augment p (d+1+1) u) (d+1):=by
    apply (active _ _ _ _ _).mpr
    exact lt_of_lt_of_eq H (nextSize z C h i p d u)
  unfold roomFor
  rw [layoutSize]
  refine ⟨(availableBeam cap (by omega) 1 (by decide) E).1,
    (availableBeam cap (by omega) 2 (by decide) E).1,?_⟩
  have T:=priceLast cap h i p u H
  dsimp only at T
  rw [show addDigit p d u=augment p (d+1+1) u from rfl,at_digit,nextRoom,nextRoom] at T
  unfold id layout
  rw [show d+1+1=d+2 from rfl] at T
  omega
end
theorem earlyRow (cap:Plan z B C) (g:d+1<B) (h:K) (p:ℤ) :
    fitsRow (layout z C h p d)
      (avail z C h p (d+1) 1) (avail z C h p (d+1) 2)
      (remain z C h p (d+1)) id:=by
  intro i u H
  have E:ActiveAt z h i (augment p (d+1+1) u) (d+1):=by
    apply (active _ _ _ _ _).mpr
    exact lt_of_lt_of_eq H (nextSize z C h i p d u)
  unfold roomFor
  rw [layoutSize]
  refine ⟨(availableBeam cap g.le 1 (by decide) E).1,(availableBeam cap g.le 2 (by decide) E).1,?_⟩
  have T:=priceAt cap g h i p u H
  dsimp only at T
  have F:=pay_same z C (keep p d u)
  rw [←F,show addDigit p d u=augment p (d+1+1) u from rfl,at_digit,nextRoom,nextRoom] at T
  unfold remain layout id
  rw [show d+1+1=d+2 from rfl] at T ⊢
  omega

end Torus.Pencil.Fuse.Arbor.Window
