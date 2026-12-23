import TorusFiveArborReserveTipHeavy
import TorusFiveArborBranchRayLastRows
namespace Torus.Pencil.Fuse.Arbor.Window
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

section
/-- Allow the available budget to depend on one more output digit.
This allows a width-27 policy to be represented inside a fourth input level. -/
structure Plan (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) : Prop where
  local_eq : ∀{d x y:ℕ},(3:ℤ)^(d+1)∣z y-z x→∀r, C x d r=C y d r
  valid : ∀{x:ℕ},x<81→∀{d:ℕ} {r:K},(d,r)∈Allowed 3 (B+1)→
    load 4 d r z x≤C x d r ∧ C x d r≤27
  total : ∀{x:ℕ},x<81→(∑w∈Allowed 3 (B+1),C x w.1 w.2)≤297

def fund (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (d:ℕ) (r:K) :=
  min 27 ((range 81).sup (fun x=>if z x≡p [ZMOD (3:ℤ)^(d+1)] then C x d r else 0))

def paid (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (d:ℕ) :=
   ∑s∈range d,(fund z C p s 1+fund z C p s 2)

theorem low_fund (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (d:ℕ) (r:K) :
    fund z C p d r≤27:=min_le_left _ _

theorem approved (g:d≤B) (side:r≠0 ∨ d=B) : (d,r)∈Allowed 3 (B+1):=by
  exact allowed_iff.mpr ⟨by omega,side.imp_right (fun f=>by omega)⟩

theorem account_at (cap:Plan z B C) (hx:x<81) (g:d≤B) (side:r≠0 ∨ d=B)
    (Q:z x≡p [ZMOD (3:ℤ)^(d+1)]):fund z C p d r=C x d r:=by
  apply le_antisymm
  · apply (min_le_right _ _).trans
    apply Finset.sup_le
    intro y _
    split
    next t=>exact (cap.local_eq (Int.modEq_iff_dvd.mp (t.trans Q.symm)) r).le
    exact Nat.zero_le _
  apply le_min (cap.valid hx (approved g side)).2
  exact le_trans (le_of_eq (ite_eq_left Q (e:=0) (t:=C x d r)).symm)
    (le_sup (s:=range 81) (f:=fun y=>if z y≡p [ZMOD (3:ℤ)^(d+1)] then C y d r else 0)
      (mem_range.mpr hx))

theorem pay_next (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (d:ℕ):
    paid z C p (d+1)=paid z C p d+(fund z C p d 1+fund z C p d 2):=sum_range_succ _ _

theorem pay_same (z:ℕ→ℤ) (C:Policy 3) (D:p ≡ q [ZMOD (3:ℤ)^d]):
    paid z C p d=paid z C q d:=by
  refine sum_congr rfl ?_
  intro s hs
  have E:=D.of_dvd (pow_dvd_pow _ (show s+1≤d from mem_range.mp hs))
  simp only [fund,show ∀ x:ℕ,z x ≡p [ZMOD (3:ℤ)^(s+1)] ↔ z x ≡q [ZMOD (3:ℤ)^(s+1)] from
    fun _=>⟨fun U=>U.trans E,fun U=>U.trans E.symm⟩]

theorem finish_paid (cap:Plan z B C) (hx:x<81) (Q:z x≡p [ZMOD (3:ℤ)^(B+2)]):
    paid z C p (B+1)+fund z C p B 0≤297:=by
  have T:=cap.total hx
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
end

section
def roomAt (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (r:K):=
    (fund z C p d r - outside z h i p d r)/9

theorem roomAt_le (z:ℕ→ℤ) (C:Policy 3) (h i:K) (p:ℤ) (d:ℕ) (r:K) :
    roomAt z C h i p d r≤3:=by
  have:=low_fund z C p d r
  unfold roomAt;omega

theorem billAt (H:k∈take z h i p d j) (g:d≤B) (cap:Plan z B C) (r:K) (good:r≠0 ∨ d=B):
    outside z h i p d r+
    (∑l:K,∑m:K,power z (addr h i j k) (addr h i l m) d r)≤fund z C p d r:=by
  let f:=fun x:K×K=>addr h i x.1 x.2
  let S:=univ.image f
  let cost:=fun y=>power z (addr h i j k) y d r
  have D:Disjoint (exterior h i) S:=by
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨⟨l,m⟩,_,rfl⟩:=mem_image.mp h2
    exact (mem_filter.mp h1).2 (base h i l m)
  have L:exterior h i∪S⊆range 81:=by
    intro x hx
    rcases mem_union.mp hx with g|g
    · exact (mem_filter.mp g).1
    obtain ⟨⟨l,m⟩,_,rfl⟩:=mem_image.mp g
    exact mem_range.mpr (lt h i l m)
  have Q:=sum_le_sum_of_subset_of_nonneg (f:=cost) L (fun _ _ _=>Nat.zero_le _)
  rw [sum_union D] at Q
  have X:outside z h i p d r≤∑y∈exterior h i,cost y:=sum_le_sum (fun _ t=>exterior_cost H t r)
  have Z:load 4 d r z (addr h i j k)≤fund z C p d r:=by
    rw [account_at cap (lt h i j k) g good ((mem_filter.mp H).2.of_dvd (pow_dvd_pow _ (by omega)))]
    exact (cap.valid (lt h i j k) (approved g good)).1
  apply le_trans _ (Q.trans Z)
  apply Nat.add_le_add X
  unfold S f
  rw [sum_image (inj h i).injOn,Fintype.sum_prod_type]

theorem lineCap (H:k∈part z h i p d j u) (cap:Plan z B C) (r t:K) (g:d≤B) (good:r≠0 ∨ d=B) :
    outside z h i p d r+9*beam (arr z h i p d) j u r+
      power z (addr h i j k) (addr h i j t) d r≤fund z C p d r:=by
  let W:=fun l m=>power z (addr h i j k) (addr h i l m) d r
  have L (l:K) (n:l≠j):9*arr z h i p d l (u+r*(l-j)) ≤ ∑m:K,W l m:=by
    let S:=part z h i p d l (u+r*(l-j))
    calc
      _ =∑_∈S,9:=by rw [sum_const,smul_eq_mul,mul_comm];rfl
      _ ≤∑m∈S,W l m:=sum_le_sum (fun _ h=>ray_cost H n h)
      _ ≤ _:=sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _=>Nat.zero_le _)
  have D:=billAt (parent H) g cap r good
  have T:W j t≤∑m:K,W j m:=single_le_sum (f:=W j) (fun _ _=>Nat.zero_le _) (mem_univ t)
  obtain ⟨e,A,B,C0⟩:=Group.trio j
  have P:=L _ A.symm
  have Q:=L _ B.symm
  rw [add_sub_cancel_left,mul_one] at P
  rw [sub_right_comm,sub_self,zero_sub,mul_neg,mul_one,←sub_eq_add_neg] at Q
  change outside z h i p d r+(∑l:K,∑m:K,W l m)≤fund z C p d r at D
  conv at D=>lhs;rhs;lhs;rw [e]
  rw [sum_insert (by simp [A,B]),sum_pair C0] at D
  unfold beam
  change _+W j t≤fund z C p d r
  omega

theorem creditAt (cap:Plan z B C) (g:d≤B) (H:ActiveAt z h i p d)
    (r:K) (f:r≠0 ∨ d=B):
    outside z h i p d r+9*roomAt z C h i p d r≤fund z C p d r:=by
  obtain ⟨j,k,A⟩:=H
  have E:=billAt A g cap r f
  unfold roomAt
  omega
end

section
theorem prohibit (G:Plan z B C) (hx:x<81) (hy:y<81)
    (busy:27≤power z x y d r) (hd:d≤B) (hr:r≠0 ∨ d=B)
    {t:ℕ} (ht:t<81) (ne:t≠y) : power z x t d r=0:=by
  obtain ⟨P,Q⟩:=G.valid hx (approved hd hr)
  have c:load 4 d r z x≤27:=P.trans Q
  have l:({y,t}:Finset ℕ)⊆range 81:=by simp [insert_subset_iff,hy,ht]
  have V:=sum_le_sum_of_subset_of_nonneg (f:=fun u=>power z x u d r) l (fun _ _ _=>Nat.zero_le _)
  rw [sum_pair ne.symm] at V
  change ∑u∈range 81,power z x u d r≤27 at c
  omega

theorem separate (cap:Plan z B C) (n:l≠m)
    (H:edge z h i j k l d r) (Q:edge z h i j k m d w) (g:d≤B) (ne:r≠0 ∨ d=B):
    r≠w:=by
  rintro rfl
  have:=prohibit cap (lt h i j k) (lt h i j l) H g ne
    (lt h i j m) (Envelope.apart h i j n.symm)
  unfold edge at Q
  omega

theorem absent (H:d≤B) (cap:Plan z B C) (h i j:K) (p:ℤ) :
    arr z h i p (d+1) j 0=0 ∨ arr z h i p (d+1) j 1=0 ∨ arr z h i p (d+1) j 2=0:=by
  by_contra! h'
  unfold arr at h'
  obtain ⟨k,X⟩:=card_pos.mp (Nat.pos_of_ne_zero h'.1)
  obtain ⟨l,Y⟩:=card_pos.mp (Nat.pos_of_ne_zero h'.2.1)
  obtain ⟨m,Z⟩:=card_pos.mp (Nat.pos_of_ne_zero h'.2.2)
  have kl:=diff X Y (by decide)
  have km:=diff X Z (by decide)
  have lm:=diff Y Z (by decide)
  obtain ⟨a,A,e⟩:=edge_split X Y kl (by decide)
  obtain ⟨b,B,f⟩:=edge_split X Z km (by decide)
  obtain ⟨c,C,g⟩:=edge_split Y Z lm (by decide)
  have U:=separate cap lm e f H (.inl A)
  have V:=separate cap km (flip_edge e) g H (.inl A)
  have W:=separate cap kl (flip_edge f) (flip_edge g) H (.inl B)
  exact (all_signs a b c 0 U V W).elim A (fun h=>h.elim B C)

theorem representation (cap:Plan z B C) (h i j:K) (p:ℤ) (g:d≤B):
    ∃a:Letter,Profile (arr z h i p (d+1)) j a:=
  profile _ _ (line_size z h i p (d+1) j) (absent g cap h i j p)

theorem gather (cap:Plan z B C) (h i:K) (p:ℤ) (g:d≤B) :
    ∃R,Cells (arr z h i p (d+1)) R:=by
  choose L H using (fun j=>representation cap h i j p g)
  exact ⟨fun j=>kind (L j),fun j=>⟨L j,H j,rfl⟩⟩
end
end Torus.Pencil.Fuse.Arbor.Window
