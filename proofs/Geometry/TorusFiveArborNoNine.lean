import TorusFiveArborOther
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

theorem matchMinimum : ∀a∈fullTwin,∀b∈fullTwin,
    ¬fitsRow (trio a b (0,0,0)) 4 4 18 id:=by decide +kernel

theorem Couple.noNine (H:Couple z B C p h i u x y):
    x+y=0 ∧ avail z C h (augment p 3 u) 3 1=4 ∧ avail z C h (augment p 3 u) 3 2=4:=by
  rcases H.paired with E|⟨E,V⟩
  · exact E
  let q:=augment p 3 u
  have W (t:K):bulk z t q 3=bulk z t p 3:=
    sum_congr rfl fun v _=>hits_eq z t v 3 (keep p 1 u).symm
  have L:=total3 z h q
  rw [W,W,H.endpoints.1,H.endpoints.2.1,zero_far,show (3:ℕ)+1=4 by decide] at L
  have U:bulk z (h+1) q 4≤18:=H.low (.inl rfl)
  have D:bulk z (h-1) q 4≤18:=H.low (.inr rfl)
  obtain ⟨j,v,R⟩:=H.included
  obtain ⟨X,Y,_⟩:=atEntry (d:=2) H.credit.start.site.state H.credit.start.high.le h j q v R
  rw [show (2:ℕ)+1=3 by decide] at X Y
  have:=low_fund z C q 3 1
  have:=low_fund z C q 3 2
  change 15≤avail z C h q 3 1+avail z C h q 3 2 at V
  exfalso
  omega

theorem Buffer.noLoss (R:Buffer z B C p x y) (P:Unpaired z h i p):x+y=0:=by
  obtain ⟨_,_,u,A,D⟩:=R.together P
  exact (Couple.noNine (u:=u) ⟨R,P,A,D⟩).1

theorem Couple.tight (H:Couple z B C p h i u x y):
    let q:=augment p 3 u
    fund z C q 3 1=farther z h q 3 1+12 ∧ fund z C q 3 2=farther z h q 3 2+12:=by
  intro q
  obtain ⟨O,A,D⟩:=H.noNine
  let M:=layout z C h q 2
  have X:encode (M i)∈fullTwin:=by
    have:= (H.mode (.inl rfl)).1
    rw [O] at this
    exact this
  have Y:encode (M (i+1))∈fullTwin:=by
    have:= (H.mode (.inr rfl)).1
    rw [O] at this
    exact this
  have E:encode (M (i-1))=(0,0,0):=by
    apply absentRow
    intro v
    have T:hits z h (i-1) q 4=0:=Wing.missing (d:=1) H.zero u
    exact (nextSize z C h (i-1) q 2 v).trans (Wing.missing (d:=2) T _)
  have R:trio (encode (M i)) (encode (M (i+1))) (0,0,0)=shiftRows M i:=by
    rw [←E]
    funext j
    unfold trio shiftRows
    rw [decode,decode,decode]
    rcases digits j with rfl|rfl|rfl <;> simp [show (2:K)≠0 by decide,show (2:K)≠1 by decide,
      show i+2=i-1 from (by decide:∀i:K,i+2=i-1) i]
  have N:=matchMinimum _ X _ Y
  rw [R] at N
  have F:=rowEarly (d:=2) H.credit.start.site.state H.credit.start.high h (augment p 3 u)
  rw [show (2:ℕ)+1=3 by decide,A,D] at F
  have G:19≤remain z C h q 3:=by
    by_contra! L
    exact N ((F.rotate i).increase (by change remain z C h q 3≤18;omega))
  have W (t:K):bulk z t q 3=bulk z t p 3:=
    sum_congr rfl fun v _=>hits_eq z t v 3 (keep p 1 u).symm
  have L:=total3 z h q
  rw [W,W,H.endpoints.1,H.endpoints.2.1] at L
  have S:paid z C q 3+(x+y)=162:=H.paid3
  change avail z C h q 3 1=4 at A
  change avail z C h q 3 2=4 at D
  unfold avail at A D
  unfold remain at G
  rw [pay_next] at G
  omega

#print axioms Buffer.noLoss
#print axioms Couple.tight

end Torus.Pencil.Fuse.Arbor
