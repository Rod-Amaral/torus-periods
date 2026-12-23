import TorusFiveArborWaveEqual
namespace Torus.Pencil.Fuse.Arbor.Window
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B N:ℕ} {C:Policy 3} {R:K→ℕ}

/-- An upper bound restricted to a fixed output class. -/
def On (z:ℕ→ℤ) (C:Policy 3) (B:ℕ) (p:ℤ) (d N:ℕ):Prop :=
  ∀x<81,z x≡p [ZMOD (3:ℤ)^(d+2)] → (∑w∈Allowed 3 (B+1),C x w.1 w.2)≤N

theorem On.down (V:On z C B p d N) (u:K):On z C B (addDigit p d u) (d+1) N:=by
  intro x X W
  exact V x X ((W.of_dvd (pow_dvd_pow _ (show d+2≤d+1+2 by omega))).trans (keep p d u).symm)

theorem track_sum (cap:Plan z B C) (J₁:On z C B p B N) (hx:x<81) (Q:z x≡p [ZMOD (3:ℤ)^(B+2)]):
    paid z C p (B+1)+fund z C p B 0≤N:=by
  have T:=J₁ x hx Q
  have E:Allowed 3 (B+1) = insert (B,0) (range (B+1) ×ˢ ({1,2}:Finset K)):=by
    ext ⟨s,t⟩
    rw [allowed_iff,mem_insert,mem_product,mem_range,Prod.mk.injEq]
    have V : t≠0 ↔ t∈({1,2}:Finset K) := (by decide : ∀u:K,u≠0 ↔ u∈({1,2}:Finset K)) t
    rw [←V]
    by_cases hr:t=0 <;> simp [hr]
    omega
  rw [E,sum_insert (by simp [show (0:K)≠2 by decide]),sum_product] at T
  have U:paid z C p (B+1)=∑s∈range (B+1),∑r∈({1,2}:Finset K),C x s r:=by
    apply sum_congr rfl
    intro s hs
    have g:s≤B:=Nat.le_of_lt_succ (mem_range.mp hs)
    have V:=Q.of_dvd (pow_dvd_pow _ (show s+1≤B+2 by omega))
    rw [sum_pair (by decide),account_at cap hx g (.inl (by decide)) V,
      account_at cap hx g (.inl (by decide)) V]
  rw [U,account_at cap hx le_rfl (.inr rfl) (Q.of_dvd (pow_dvd_pow _ (by omega))),add_comm]
  exact T

theorem track_end {R:K→ℕ} (cap:Plan z B C) (pos:0<B)
    (H:Cells (arr z h i p B) R) (V:ActiveAt z h i p B) (J₁:On z C B p B N):
    paid z C p B+flow z h i p B+9*Price R≤N:=by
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
  obtain ⟨j,k,e⟩:=V
  have Z:=track_sum cap J₁ (lt h i j k) (mem_filter.mp e).2
  rw [pay_next] at Z
  change paid z C p B+flow z h i p B+9*Wing.cost (kind a) (kind b) (kind c)≤N
  omega

theorem track_depth {p:ℤ} {d:ℕ} {R:K→ℕ} (cap:Plan z B C) (pos:0<d) (g:d≤B)
    (H:Cells (arr z h i p d) R) (V:ActiveAt z h i p d) (J₁:On z C B p d N):
    paid z C p d+flow z h i p d+9*Price R≤N:=by
  by_cases e:d=B
  · subst d;exact track_end cap pos H V J₁
  obtain ⟨u,T,U⟩:=defer cap g H V
  obtain ⟨S,P⟩:=gather cap h i (addDigit p d u) g
  have E:=track_depth cap (by omega : 0<d+1) (by omega) P T (J₁.down u)
  have J:=U S P
  have L:=next_flow z h i d (keep p d u)
  have W:=distribute_sum z h i p pos
  have A:=creditAt cap g V 1 (.inl (by decide))
  have D:=creditAt cap g V 2 (.inl (by decide))
  have F:=credit_for (R:=R) (x:=roomAt z C h i p d 1) (y:=roomAt z C h i p d 2)
    H.rows (roomAt_le _ _ _ _ _ _ _) (roomAt_le _ _ _ _ _ _ _)
  rw [←pay_same z C ((keep p d u).of_dvd (pow_dvd_pow _ (show d+1≤d+2 by omega))),pay_next] at E
  omega
termination_by B-d
decreasing_by omega

theorem track_after (cap:Plan z B C) (g:d<B) (H:Cells (arr z h i p d) R) (V:ActiveAt z h i p d) (J₁:On z C B p d N):
    paid z C p (d+1)+outside z h i p d 0+
      9*Demand R (roomAt z C h i p d 1) (roomAt z C h i p d 2)≤N:=by
  obtain ⟨u,T,U⟩:=defer cap g.le H V
  obtain ⟨S,P⟩:=gather cap h i (addDigit p d u) g.le
  have E:=track_depth cap (by omega : 0<d+1) g P T (J₁.down u)
  have J:=U S P
  have L:=next_flow z h i d (keep p d u)
  rw [←pay_same z C ((keep p d u).of_dvd (pow_dvd_pow _ (show d+1≤d+2 by omega)))] at E
  omega

theorem track_price (cap:Plan z B C) (g:d+1<B) (h i:K) (p:ℤ) (u:K)
    (V:0<points (nextType z C h i p d u)) (J₁:On z C B (addDigit p d u) (d+1) N) :
    let q:=addDigit p d u
    paid z C q (d+2)+outside z h i q (d+1) 0+
      9*ask (nextType z C h i p d u) (roomAt z C h i q (d+1) 1) (roomAt z C h i q (d+1) 2)≤N:=by
  intro q
  rw [nextSize] at V
  have E:ActiveAt z h i q (d+1):=(active _ _ _ _ _).mpr V
  obtain ⟨S,P⟩:=gather cap h i q (by omega : d≤B)
  have D:=track_after cap g P E J₁
  have J:=refines (p:=p) (u:=u) cap (by omega : d≤B) P
  have U (r:K):roomAt z C h i q (d+1) r≤3:=roomAt_le _ _ _ _ _ _ _
  have W:=(decrease J (U 1) (U 2)).2
  rw [quoteAt _ _ _ _ _ _ _ (U 1) (U 2)]
  rw [show d+1+1=d+2 from rfl] at D
  omega

theorem track_point (cap:Plan z B C) (g:d+1<B)
    (H:0<points (layout z C h p d i u)) (J₁:On z C B (addDigit p d u) (d+1) N):
    paid z C p (d+2)+farther z h p (d+1) 0+
    3*beam (loadMap (layout z C h p d)) i u 0+
    9*roomFor (layout z C h p d) (avail z C h p (d+1) 1) (avail z C h p (d+1) 2) i u≤N:=by
  have E:=track_price cap g h i p u H J₁
  dsimp only at E
  have A:=pay_same z C (keep p d u)
  rw [←A,show addDigit p d u=augment p (d+1+1) u from rfl,at_digit,nextRoom,nextRoom] at E
  unfold roomFor
  rw [layoutSize]
  unfold layout
  rw [show d+1+1=d+2 from rfl] at E
  omega

end Torus.Pencil.Fuse.Arbor.Window
