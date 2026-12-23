import TorusFiveArborCouple
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

theorem fitsRow.increase {n' m:ℕ} (H:fitsRow M x y m id) (L:m≤n'):
    fitsRow M x y n' id:=by
  intro i u W
  obtain ⟨A,D,E⟩:=H i u W
  exact ⟨A,D,E.trans L⟩

theorem absentRow (M:Map') (i:K) (H:∀u:K,points (M i u)=0):
    encode (M i)=(0,0,0):=by
  have E (u:K):M i u=0:=by
    have T:=H u
    unfold points Wing.mass at T
    split_ifs at T
    omega
  rw [encode,E,E,E]

theorem matchPair {m:ℕ} (T:x≤9) (W:y≤9)
    (Q:fitsRow M x y m id) (G:3*(x+y+m)≤81+n)
    (A:encode (M i)∈twinList n) (D:encode (M (i+1))∈twinList n)
    (E:encode (M (i-1))=(0,0,0)) (O:n=0 ∨ n=9):
    (n=0 ∧ x=4 ∧ y=4) ∨ (n=9 ∧ 15≤x+y):=by
  have R:trio (encode (M i)) (encode (M (i+1))) (0,0,0)=shiftRows M i:=by
    rw [←E]
    funext j
    unfold trio shiftRows
    rw [decode,decode,decode]
    rcases digits j with rfl|rfl|rfl <;> simp [show (2:K)≠0 by decide,show (2:K)≠1 by decide,show i+2=i-1 from (by decide:∀i:K,i+2=i-1) i]
  rcases O with rfl|rfl
  · have V:=twinsPaid _ A _ D ⟨_,Nat.lt_succ_iff.mpr T⟩ ⟨_,Nat.lt_succ_iff.mpr W⟩ (by dsimp only;omega)
    rw [R] at V
    exact .inl ⟨rfl,V ((Q.rotate i).increase (by dsimp only;omega))⟩
  have V:=shortPaid _ A _ D ⟨_,Nat.lt_succ_iff.mpr T⟩ ⟨_,Nat.lt_succ_iff.mpr W⟩ (by dsimp only;omega)
  rw [R] at V
  exact .inr ⟨rfl,V ((Q.rotate i).increase (by dsimp only;omega))⟩

theorem Couple.included (H:Couple z B C p h i u x y):
    Arbor.included (layout z C h (augment p 3 u) 2):=by
  by_contra L
  have D:=census z h i (augment p 3 u) 2
  rw [show (2:ℕ)+2=4 by decide] at D
  have E (v:K):tag z h i (augment p 3 u) 4 v=0:=by
    rw [show (4:ℕ)=2+2 by decide,←nextSize z C h i _ 2 v]
    exact Nat.eq_zero_of_le_zero (le_of_not_gt fun t=>L ⟨i,v,t⟩)
  rw [sum_eq_zero (fun v _=>E v)] at D
  exact (by decide:(0:ℕ)≠9) (D.trans H.left)

theorem Couple.paired (H:Couple z B C p h i u x y):
    let q:=augment p 3 u
    let a:=avail z C h q 3 1
    let b:=avail z C h q 3 2
    (x+y=0 ∧ a=4 ∧ b=4) ∨ (x+y=9 ∧ 15≤a+b):=by
  intro q a b
  have cap:=H.credit.start.site.state
  have g:=H.credit.start.high
  have W:=(H.mode (j:=i) (.inl rfl))
  have V (t:K):bulk z t q 3=bulk z t p 3:=
    sum_congr rfl fun v _=>hits_eq z t v 3 (keep p 1 u).symm
  have E:=joint (d:=2) cap g.le h q H.included
  have L:=total3 z h q
  rw [V,V,H.endpoints.1,H.endpoints.2.1] at L
  apply matchPair (Arbor.nine _ _ _ _ _ _) (Arbor.nine _ _ _ _ _ _)
    (rowEarly (d:=2) cap g h q) _ W.1 (H.mode (.inr rfl)).1 _ W.2
  · rw [show (2:ℕ)+1=3 by decide] at E ⊢
    have D:paid z C q 3+(x+y)=162:=H.paid3
    omega
  apply absentRow
  intro v
  have T:hits z h (i-1) q 4=0:=Wing.missing (d:=1) H.zero u
  exact (nextSize z C h (i-1) q 2 v).trans (Wing.missing (d:=2) T _)

#print axioms Couple.paired

end Torus.Pencil.Fuse.Arbor
