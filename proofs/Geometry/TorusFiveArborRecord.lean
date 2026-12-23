import TorusFiveArborSheet
import TorusFiveArborBlocked
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

theorem Couple.visibleAt (H:Couple z B C p h i u x y) (J:j=h+1 ∨ j=h-1):
    visible (around (sheet z p j) u):=by
  obtain ⟨X,Y⟩:=H.funds
  have:=low_fund z C p 3 1
  have:=low_fund z C p 3 2
  have U (v:K) (V:0<sheet z p j v):=sheetLimit H.credit.start.site.state H.credit.start.high V
  have W:=H.main.1
  unfold visible around
  simp only
  refine ⟨?_,by rcases J with rfl|rfl <;> omega,?_,by rcases J with rfl|rfl <;> omega⟩
  all_goals
    apply or_iff_not_imp_left.mpr
    intro N
    obtain ⟨L,R⟩:=U _ (Nat.pos_of_ne_zero N)
    rcases J with rfl|rfl <;>
      simp only [beam,(by decide:∀i:K,i+2=i-1) _,
        (by decide:∀i:K,i-2=i+1) _,(by decide:∀i:K,i+1+1=i-1) _,
        (by decide:∀i:K,i-1-1=i+1) _,add_sub_cancel_right,sub_add_cancel] at L R <;> omega

theorem Couple.cash (H:Couple z B C p h i u x y) (J:j=h+1 ∨ j=h-1):
    avail z C j p 2 1=9 ∧ avail z C j p 2 2=9 ∧ remain z C j p 2=30:=by
  obtain ⟨U,V,W⟩:=H.endpoints
  obtain ⟨_,A,D,_⟩:=Group.trio h
  have E:=packed_bulk (H.pair.away _ A.symm)
  have F:=packed_bulk (H.pair.away _ D.symm)
  have G:bulk z h p 2=18:=by rw [bulk,sum3 _ i,H.pair.row,H.pair.mate,H.pair.other]
  have T:=far_sum z j p
  have L:=H.noNine.1
  have Q:=H.credit.expense
  have X:=H.credit.X
  have Y:=H.credit.Y
  unfold avail remain
  rcases J with rfl|rfl <;>
    simp only [zero_far,show (2:ℕ)+1=3 by decide,(by decide:∀i:K,i+1+1=i-1) _,
       (by decide:∀i:K,i-1-1=i+1) _,add_sub_cancel_right,sub_add_cancel] at T ⊢ <;> omega

def fingerprint (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (u j:K) : Vec × Vec:=
  (around (sheet z p j) u,profileOf (layout z C j p 1) 9 9 u)

theorem Couple.record (H:Couple z B C p h i u x y) (J:j=h+1 ∨ j=h-1):
    fingerprint z C p u j∈records:=by
  have L:=H.otherSix J
  have R (k:K):encode (layout z C j p 1 k)∈shortTwin:=contains (L k)
  have E:printsAt (layout z C j p 1):=by
    have Q:=printTest _ (R 0) _ (R 1) _ (R 2)
    have D (M:Map'):trio (encode (M 0)) (encode (M 1)) (encode (M 2))=M:=by
      funext a
      unfold trio
      rw [decode,decode,decode]
      rcases digits a with rfl|rfl|rfl <;> rfl
    rwa [D] at Q
  have W:=rowEarly (d:=1) H.credit.start.site.state (by have:=H.credit.start.high;omega) j p
  obtain ⟨A,B,D⟩:=H.cash J
  rw [show (1:ℕ)+1=2 by decide,A,B,D] at W
  have V:=E W u
  rw [formSheet] at V
  exact V (H.visibleAt J)

#print axioms Couple.record

end Torus.Pencil.Fuse.Arbor
