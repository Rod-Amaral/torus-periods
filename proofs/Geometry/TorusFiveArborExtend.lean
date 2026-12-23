import TorusFiveArborRecord
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

theorem Couple.impossible (H:Couple z B C p h i u x y):False:=by
  let q:=augment p 3 u
  let a:=h+1
  have cap:=H.credit.start.site.state
  have g:=H.credit.start.high
  have P:=poolAt (d:=1) cap (by omega) a p u
  obtain ⟨A,D,_⟩:=H.cash (.inl rfl)
  unfold a at P
  simp only [show (1:ℕ)+1=2 by decide,A,D,show addDigit p 1 u=q from rfl] at P
  apply impossibleAt P (rowEarly (d:=2) cap g (h+1) q)
  have V:=twinBlocked _ (H.record (.inl rfl)) _ (H.record (.inr rfl))
  have T (r:K):fund z C q 3 r=fund z C p 3 r:=sameFund z C 3 r (keep p 1 u).symm
  have E:paid z C q 3=162:=by
    have S:paid z C q 3+(x+y)=162:=H.paid3
    rw [H.noNine.1,add_zero] at S
    exact S
  unfold atTwin fingerprint around at V
  dsimp only at V
  rw [←H.funds.1,←H.funds.2] at V
  specialize V (low_fund z C p 3 1) (low_fund z C p 3 2)
  change prevents (profileOf (layout z C (h+1) p 1) 9 9 u)
    (avail z C (h+1) q 3 1) (avail z C (h+1) q 3 2) (remain z C (h+1) q 3)
  unfold avail remain
  rw [pay_next z C q 3,E,T,T]
  unfold q
  rw [sheetBeam,sheetBeam,sheetBeam,beam,beam,beam,add_zero,sub_zero,
    (by decide:∀i:K,i+1+1=i-1) h,add_sub_cancel_right,
    (by decide:∀i:K,i+2=i-1) u,(by decide:∀i:K,i-2=i+1) u,H.main.1,H.main.2.1,H.main.2.2,
    add_zero,add_zero,show ∀n:ℕ,297-(162+n)=135-n from fun _=>by omega]
  exact V

theorem Buffer.impossible (R:Buffer z B C p x y) (P:Unpaired z h i p):False:=by
  obtain ⟨_,_,u,A,D⟩:=R.together P
  exact Couple.impossible (u:=u) ⟨R,P,A,D⟩

theorem Early.extend (H:Early z B C)
    (F:∀h i p, Unpaired z h i p → ∃v<81,z v≡p [ZMOD (3:ℤ)^2] ∧ 45≤C v 2 1+C v 2 2):Prefix 3 4 2 z:=by
  rcases H.split with P|⟨h,i,p,P⟩
  · exact P
  obtain ⟨v,L,E,G⟩:=F h i p P
  have Q:45≤fund z C p 2 1+fund z C p 2 2:=by
    rw [account_at H.site.state L (by have:=H.high;omega) (.inl (by decide)) E,
      account_at H.site.state L (by have:=H.high;omega) (.inl (by decide)) E]
    exact G
  have:=low_fund z C p 2 1
  have:=low_fund z C p 2 2
  have R:Buffer z B C p (27-fund z C p 2 1) (27-fund z C p 2 2):=
    ⟨H,H.spent P.row,by omega,by omega,by omega⟩
  exact (R.impossible P).elim

#print axioms Couple.impossible
#print axioms Early.extend

end Torus.Pencil.Fuse.Arbor
