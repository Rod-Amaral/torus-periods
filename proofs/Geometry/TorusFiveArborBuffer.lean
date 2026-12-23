import TorusFiveArborSplit
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

structure Buffer (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) (p:ℤ) (x y:ℕ):Prop where
  start : Early z B C
  spent : paid z C p 2=108
  X : fund z C p 2 1+x=27
  Y : fund z C p 2 2+y=27
  small : x+y≤9

theorem Early.spent (H:Early z B C) (P:hits z h i p 2=9):paid z C p 2=108:=by
  have E (d:ℕ) (g:d<2) (r:K) (nr:r≠0):fund z C p d r=27:=by
    have D:=hit_all (d:=0) P 0 0
    rw [account_at H.site.state (lt h i 0 0) (by have:=H.high;omega) (.inl nr)
        (D.of_dvd (pow_dvd_pow _ g.le))]
    exact H.funds _ (lt _ _ _ _) d g r nr
  rw [pay_next,pay_next,E _ (by decide) _ (by decide),E _ (by decide) _ (by decide),
    E _ (by decide) _ (by decide),E _ (by decide) _ (by decide)]
  rfl

theorem Buffer.expense (R:Buffer z B C p x y):paid z C p 3+x+y=162:=by
  rw [pay_next,R.spent]
  have:=R.X
  have:=R.Y
  omega

theorem Buffer.limits (R:Buffer z B C p x y) (V:ActiveAt z h i (augment p 3 u) 2):
    let q:=augment p 3 u
    outside z h i q 2 1+x≤27 ∧ outside z h i q 2 2+y≤27:=by
  have g:2≤B:=by have:=R.start.high;omega
  have X:=creditAt R.start.site.state g V 1 (.inl (by decide))
  have Y:=creditAt R.start.site.state g V 2 (.inl (by decide))
  rw [fresh] at X Y
  have:=R.X
  have:=R.Y
  dsimp only
  omega

set_option maxHeartbeats 650000
theorem Buffer.test (R:Buffer z B C p x y) (W:blocks (arr z h i p 1))
    (L:hits z h i p 3=9 ∨ 0<outside z h i p 1 1 ∨ 0<outside z h i p 1 2)
    (u:K) :
    let q:=augment p 3 u
    toll (tag z h i p 3 u) (outside z h i q 2 0-x-y)
      (outside z h i q 2 1+x) (outside z h i q 2 2+y):=by
  intro q G
  have V:ActiveAt z h i q 2:=(active _ _ _ _ 2).mpr G
  have J:thick (arr z h i p 1) ∨ roomAt z C h i p 1 1<3 ∨ roomAt z C h i p 1 2<3:=by
    rcases L with L|L
    · exact .inl (full L)
    · have:=low_fund z C p 1 1
      have:=low_fund z C p 1 2
      unfold roomAt;omega
  have P:=Wing.bill W (line_size z h i p 1) J (roomAt_le z C h i p 1 1) (roomAt_le z C h i p 1 2)
    (roomAt_le z C h i q 2 1) (roomAt_le z C h i q 2 2) u
  rw [col_count,show (1:ℕ)+2=3 by decide] at P
  have T:=priceAt (d:=1) R.start.site.state (by have:=R.start.high;omega)
    h i p u (by rw [nextSize];exact G)
  dsimp only at T
  rw [quoteAt _ _ _ _ _ _ _ (roomAt_le _ _ _ _ _ _ _) (roomAt_le _ _ _ _ _ _ _),
    ←pay_same z C (keep p 1 u)] at T
  have U:outside z h i q 2 0+9*minBill (tag z h i p 3 u) (roomAt z C h i q 2 1)
      (roomAt z C h i q 2 2)≤135+x+y:=by
    have E:=R.expense
    rw [show (1:ℕ)+1=2 by decide,show (1:ℕ)+2=3 by decide,show addDigit p 1 u=q from rfl] at T
    omega
  obtain ⟨X,Y⟩:=R.limits V
  have M:=R.small
  have A:roomAt z C h i q 2 1=(27-(outside z h i q 2 1+x))/9:=by
    unfold roomAt q
    rw [fresh]
    have:=R.X
    omega
  have D:roomAt z C h i q 2 2=(27-(outside z h i q 2 2+y))/9:=by
    unfold roomAt q
    rw [fresh]
    have:=R.Y
    omega
  rw [A,D] at U
  apply toll_of X Y _ G
  unfold minBill at U ⊢
  split_ifs at U ⊢ <;> omega

#print axioms Buffer.test

end Torus.Pencil.Fuse.Arbor
