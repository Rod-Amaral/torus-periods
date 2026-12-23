import TorusFiveArborDescend
import TorusFiveWingSummary
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

abbrev Plan (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) := Account 3 4 B 3 z C

def fund (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (d:ℕ) (r:K) :=
  min 27 ((range 81).sup (fun x=>if z x≡p [ZMOD (3:ℤ)^d] then C x d r else 0))

def paid (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (d:ℕ) :=
   ∑s∈range d,(fund z C p s 1+fund z C p s 2)

theorem low_fund (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (d:ℕ) (r:K) :
    fund z C p d r≤27:=min_le_left _ _

theorem approved (g:d≤B) (side:r≠0 ∨ d=B) : (d,r)∈Allowed 3 (B+1):=by
  exact allowed_iff.mpr ⟨by omega,side.imp_right (fun f=>by omega)⟩

theorem account_at (cap:Plan z B C) (hx:x<81) (g:d≤B) (side:r≠0 ∨ d=B)
    (Q:z x≡p [ZMOD (3:ℤ)^d]):fund z C p d r=C x d r:=by
  apply le_antisymm
  · apply (min_le_right _ _).trans
    apply Finset.sup_le
    intro y _
    split
    next t=>exact (cap.local_eq (Int.modEq_iff_dvd.mp (t.trans Q.symm)) r).le
    exact Nat.zero_le _
  apply le_min (cap.valid hx (approved g side)).2
  exact le_trans (le_of_eq (ite_eq_left Q (e:=0) (t:=C x d r)).symm)
    (le_sup (s:=range 81) (f:=fun y=>if z y≡p [ZMOD (3:ℤ)^d] then C y d r else 0)
      (mem_range.mpr hx))

theorem pay_next (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (d:ℕ):
    paid z C p (d+1)=paid z C p d+(fund z C p d 1+fund z C p d 2):=sum_range_succ _ _

theorem pay_same (z:ℕ→ℤ) (C:Policy 3) (D:p ≡ q [ZMOD (3:ℤ)^d]):
    paid z C p d=paid z C q d:=by
  refine sum_congr rfl ?_
  intro s hs
  have E:=D.of_dvd (pow_dvd_pow _ (mem_range.mp hs).le)
  simp only [fund,show ∀ x:ℕ,z x ≡p [ZMOD (3:ℤ)^s] ↔ z x ≡q [ZMOD (3:ℤ)^s] from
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
    have V:=Q.of_dvd (pow_dvd_pow _ (show s≤B+2 by omega))
    rw [sum_pair (by decide),account_at cap hx g (.inl (by decide)) V,
      account_at cap hx g (.inl (by decide)) V]
  rw [U,account_at cap hx le_rfl (.inr rfl) (Q.of_dvd (pow_dvd_pow _ (by omega))),add_comm]
  exact T

#print axioms finish_paid

end Torus.Pencil.Fuse.Arbor
