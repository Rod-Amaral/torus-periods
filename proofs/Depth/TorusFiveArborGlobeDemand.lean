import TorusFiveArborGlobeWindow
namespace Torus.Pencil.Fuse.Arbor.Window
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

section
def vacant (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (u j:K) :=
   holes (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2) j u

theorem freeDir (cap:Plan z B C) (g:d≤B) (n:r≠0)
    (H:k∈part z h i p d j u) (E:edge z h i j k l d r) :
    roomAt z C h i p d r=3 ∧ beam (arr z h i p d) j u r=0:=by
  have:=lineCap H cap r l g (.inl n)
  unfold edge at E
  have P:=low_fund z C p d r
  unfold roomAt
  omega

theorem vacantCount (cap:Plan z B C) (g:d≤B)
    (H:Profile (arr z h i (addDigit p d u) (d+1)) j a)
    (A:kind a=3 ∨ kind a=5):qty a-1≤vacant z C h i p d u j:=by
  obtain ⟨s,F⟩:=H
  obtain ⟨v,w,n,B,D⟩:=multi_form a s A
  rw [←F] at B D
  obtain ⟨k,X⟩:=card_pos.mp B
  by_cases L:1<qty a-1
  · obtain ⟨l,Y,m,Z,ne⟩:=one_lt_card.mp
      (D.symm ▸ L : 1<arr z h i (addDigit p d u) (d+1) j w)
    obtain ⟨b,U,P⟩:=edge_split X Y (diff X Y n) n
    obtain ⟨c,V,Q⟩:=edge_split X Z (diff X Z n) n
    have T:=separate cap ne P Q g (.inl U)
    have W:=freeDir cap g U (parent X) P
    have J:=freeDir cap g V (parent X) Q
    have R:qty a≤3:=by unfold qty;split_ifs <;> omega
    unfold vacant holes
    rcases digits b with rfl|rfl|rfl <;> rcases digits c with rfl|rfl|rfl <;>
      first | contradiction | rw [ite_eq_left W,ite_eq_left J];omega
  · by_cases S:qty a-1=0
    · omega
    obtain ⟨l,Y⟩:=card_pos.mp (show 0<arr z h i (addDigit p d u) (d+1) j w by omega)
    obtain ⟨b,U,P⟩:=edge_split X Y (diff X Y n) n
    have W:=freeDir cap g U (parent X) P
    unfold vacant holes
    rcases digits b with rfl|rfl|rfl
    · contradiction
    · rw [ite_eq_left W];omega
    · rw [ite_eq_left W];omega

theorem canPrice (cap:Plan z B C) (g:d≤B)
    (H:Profile (arr z h i (addDigit p d u) (d+1)) j a) :
    Eligible (arr z h i p d j u) (vacant z C h i p d u j) (kind a):=by
  rw [many H]
  rcases allowed_form a with E|E
  · have U:=vacantCount cap g H E
    obtain ⟨T,P⟩:=alternative a E
    simp [Eligible,alt,T,U,P];omega
  simp [Eligible,E]
end

section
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
end

section
theorem finish {R:K→ℕ} (cap:Plan z B C) (pos:0<B)
    (H:Cells (arr z h i p B) R) (V:ActiveAt z h i p B):
    paid z C p B+flow z h i p B+9*Price R≤297:=by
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
  have Z:=finish_paid cap (lt h i j k) (mem_filter.mp e).2
  rw [pay_next] at Z
  change paid z C p B+flow z h i p B+9*Wing.cost (kind a) (kind b) (kind c)≤297
  omega
end

section
variable {R S:K→ℕ}
theorem canPay (cap:Plan z B C) (h i:K) (p:ℤ) (g:d≤B):
    space (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2):=by
  intro j u H
  obtain ⟨k,E⟩:=card_pos.mp H
  have P:=lineCap E cap 1 k g (.inl (by decide))
  have Q:=lineCap E cap 2 k g (.inl (by decide))
  unfold roomAt
  omega

theorem discount (cap:Plan z B C) (g:d≤B)
    (H:Cells (arr z h i (addDigit p d u) (d+1)) S):
    need (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2) u ≤ Price S:=by
  let R:=fun j=>top (arr z h i p d j u) (vacant z C h i p d u j)
  have V:Refines R S:=by
    intro j
    have B:arr z h i p d j u≤3:=(card_le_univ _).trans (ZMod.card 3).le
    obtain ⟨a,A,T⟩:=H j
    refine ⟨small _ _ B,H.rows j,?_⟩
    rw [T]
    exact Envelope.picks _ _ _ (canPrice cap g A) B
  exact (decrease V (by decide:0≤3) (by decide:0≤3)).1

theorem defer (cap:Plan z B C) (g:d≤B) (H:Cells (arr z h i p d) R)
    (V:ActiveAt z h i p d):
    ∃u:K,ActiveAt z h i (addDigit p d u) (d+1) ∧
       ∀S,Cells (arr z h i (addDigit p d u) (d+1)) S→
          Demand R (roomAt z C h i p d 1) (roomAt z C h i p d 2)≤Price S:=by
  let x:=roomAt z C h i p d 1
  let y:=roomAt z C h i p d 2
  by_cases Z:Demand R x y=0
  · obtain ⟨j,k,B⟩:=V
    obtain ⟨u,T⟩:=cover B
    exact ⟨u,⟨j,k,T⟩,fun _ _=>Z.le.trans (Nat.zero_le _)⟩
  obtain ⟨a,b,c,A,B,D,L⟩:=H.names
  have W:∃u:K,Demand R x y ≤need (arr z h i p d) x y u:=by
    rw [L]
    exact transfer A B D (canPay cap h i p g) (roomAt_le _ _ _ _ _ _ _) (roomAt_le _ _ _ _ _ _ _)
  obtain ⟨u,U⟩:=W
  refine ⟨u,?_,fun _ e=>U.trans (discount cap g e)⟩
  by_contra N
  have E (j:K):arr z h i p d j u=0:=by
    by_contra P
    obtain ⟨k,F⟩:=card_pos.mp (Nat.pos_of_ne_zero P)
    exact N ⟨j,k,F⟩
  have P (j:K):Wing.next (arr z h i p d) x y j u=0:=by
    simp [Wing.next,E,top,basic,alt]
  rw [need,P,P,P,show Wing.cost 0 0 0=0 by decide +kernel] at U
  exact Z (Nat.eq_zero_of_le_zero U)
end

section
variable {R:K→ℕ}

/-- The same table prices an arbitrary number of remaining output digits. -/
theorem depth {p:ℤ} {d:ℕ} {R:K→ℕ} (cap:Plan z B C) (pos:0<d) (g:d≤B)
    (H:Cells (arr z h i p d) R) (V:ActiveAt z h i p d):
    paid z C p d+flow z h i p d+9*Price R≤297:=by
  by_cases e:d=B
  · subst d;exact finish cap pos H V
  obtain ⟨u,T,U⟩:=defer cap g H V
  obtain ⟨S,P⟩:=gather cap h i (addDigit p d u) g
  have E:=depth cap (by omega : 0<d+1) (by omega) P T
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

theorem after (cap:Plan z B C) (g:d<B) (H:Cells (arr z h i p d) R) (V:ActiveAt z h i p d):
    paid z C p (d+1)+outside z h i p d 0+
      9*Demand R (roomAt z C h i p d 1) (roomAt z C h i p d 2)≤297:=by
  obtain ⟨u,T,U⟩:=defer cap g.le H V
  obtain ⟨S,P⟩:=gather cap h i (addDigit p d u) g.le
  have E:=depth cap (by omega : 0<d+1) g P T
  have J:=U S P
  have L:=next_flow z h i d (keep p d u)
  rw [←pay_same z C ((keep p d u).of_dvd (pow_dvd_pow _ (show d+1≤d+2 by omega)))] at E
  omega
end

section
def nextType (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (u:K) :=
  childKey (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2) u

def layout (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (d:ℕ) : Map' :=
  fun i u=>nextType z C h i p d u

theorem nextSize (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (u:K):
    points (nextType z C h i p d u)=tag z h i p (d+2) u:=by
  exact (points_col (M:=arr z h i p d) (fun _ _=>(card_le_univ _).trans (ZMod.card 3).le)
    _ _ u).trans (col_count z h i p d u)

theorem layoutSize (z:ℕ→ℤ) (C:Policy 3) (h:K) (p:ℤ) (d:ℕ):
    loadMap (layout z C h p d)=counts z h p (d+2):=by
  funext i u
  exact nextSize _ _ _ _ _ _ _

theorem refines (cap:Plan z B C) (g:d≤B) {S:K→ℕ}
    (H:Cells (arr z h i (addDigit p d u) (d+1)) S):
    Refines (shapes (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2) u) S:=by
  intro j
  have B:arr z h i p d j u≤3:=(card_le_univ _).trans (ZMod.card 3).le
  obtain ⟨a,A,D⟩:=H j
  refine ⟨small _ _ B,H.rows j,?_⟩
  rw [D]
  exact Envelope.picks _ _ _ (canPrice (d:=d) (p:=p) cap g A) B

theorem quoteAt (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (u:K) (X:x≤3) (Y:y≤3):
    ask (nextType z C h i p d u) x y=Demand (shapes (arr z h i p d)
      (roomAt z C h i p d 1) (roomAt z C h i p d 2) u) x y:=by
  let R:=shapes (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2) u
  let T (j:K):Type6:=⟨R j,Nat.lt_succ_iff.mpr (small _ _
    (show arr z h i p d j u≤3 from (card_le_univ _).trans (ZMod.card 3).le))⟩
  exact ask_case (T 0) (T 1) (T 2) ⟨x,by omega⟩ ⟨y,by omega⟩

theorem priceAt (cap:Plan z B C) (g:d+1<B) (h i:K) (p:ℤ) (u:K)
    (V:0<points (nextType z C h i p d u)) :
    let q:=addDigit p d u
    paid z C q (d+2)+outside z h i q (d+1) 0+
      9*ask (nextType z C h i p d u) (roomAt z C h i q (d+1) 1) (roomAt z C h i q (d+1) 2)≤297:=by
  intro q
  rw [nextSize] at V
  have E:ActiveAt z h i q (d+1):=(active _ _ _ _ _).mpr V
  obtain ⟨S,P⟩:=gather cap h i q (by omega : d≤B)
  have D:=after cap g P E
  have J:=refines (p:=p) (u:=u) cap (by omega : d≤B) P
  have U (r:K):roomAt z C h i q (d+1) r≤3:=roomAt_le _ _ _ _ _ _ _
  have W:=(decrease J (U 1) (U 2)).2
  rw [quoteAt _ _ _ _ _ _ _ (U 1) (U 2)]
  rw [show d+1+1=d+2 from rfl] at D
  omega
end
end Torus.Pencil.Fuse.Arbor.Window
