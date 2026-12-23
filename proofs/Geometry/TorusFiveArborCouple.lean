import TorusFiveArborMode
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

structure Couple (z:ℕ→ℤ) (B:ℕ) (C:Policy 3) (p:ℤ) (h i u:K) (x y:ℕ):Prop where
  credit : Buffer z B C p x y
  pair : Unpaired z h i p
  left : tag z h i p 3 u=9
  right : tag z h (i+1) p 3 u=9

theorem Couple.paid3 (H:Couple z B C p h i u x y):
    paid z C (augment p 3 u) 3+(x+y)=162:=by
  rw [←pay_same z C (show p≡augment p 3 u [ZMOD (3:ℤ)^3] from keep p 1 u),←add_assoc]
  exact H.credit.expense

theorem Couple.zero (H:Couple z B C p h i u x y):hits z h (i-1) p 3=0:=by
  have E:=Wing.missing (d:=0) H.pair.other 0
  rwa [zero_tag] at E

theorem Couple.endpoints (H:Couple z B C p h i u x y):
    bulk z (h+1) p 3=27 ∧ bulk z (h-1) p 3=27 ∧ bulk z h p 3=18:=by
  obtain ⟨A,D⟩:=H.credit.large H.pair
  refine ⟨packed_bulk A,packed_bulk D,?_⟩
  rw [bulk,sum3 _ i,H.pair.matchA,H.pair.matchB,H.zero]

theorem Couple.far (H:Couple z B C p h i u x y):
    farther z h p 2 0=54 ∧ farther z h p 2 1=0 ∧ farther z h p 2 2=0:=by
  have T:=far_sum z h p
  obtain ⟨_,A,E,_⟩:=Group.trio h
  rw [packed_bulk (H.pair.away _ A.symm),packed_bulk (H.pair.away _ E.symm),
    zero_far,show (2:ℕ)+1=3 by decide,H.endpoints.1,H.endpoints.2.1] at T
  rw [zero_far,show (2:ℕ)+1=3 by decide,H.endpoints.1,H.endpoints.2.1]
  omega

theorem Couple.out (H:Couple z B C p h i u x y) (J:j=i ∨ j=i+1):
    let q:=augment p 3 u
    outside z h j q 2 0=81 ∧ outside z h j q 2 1=0 ∧ outside z h j q 2 2=0:=by
  have E:=totals z h j p u
  have U:=Wing.missing (d:=1) H.zero u
  rw [show (1:ℕ)+2=3 by decide] at U
  have A:beam (counts z h p 3) j u 0=9 ∧ hits z h (j+1) p 3+hits z h (j-1) p 3=9:=by
    rcases J with rfl|rfl <;>
      simp only [beam,counts,add_zero,sub_zero,(by decide:∀i:K,i+1+1=i-1) _,
        add_sub_cancel_right,U,H.left,H.right,H.zero,H.pair.matchA,H.pair.matchB] <;> decide
  intro q
  unfold q
  rw [at_digit z h j p 2 u 0,at_digit z h j p 2 u 1,at_digit z h j p 2 u 2,
      H.far.1,H.far.2.1,H.far.2.2,show (2:ℕ)+1=3 by decide]
  omega

theorem Couple.mode (H:Couple z B C p h i u x y) (J:j=i ∨ j=i+1):
    encode (layout z C h (augment p 3 u) 2 j)∈twinList (x+y) ∧ (x+y=0 ∨ x+y=9):=by
  obtain ⟨A,D,E⟩:=H.out J
  apply modeRow H.credit.start.site.state H.credit.start.high H.paid3 H.credit.small A
  · rcases J with rfl|rfl
    · exact H.left
    exact H.right
  have:=H.credit.X
  have:=H.credit.Y
  unfold roomAt
  rw [fresh,fresh,D,E]
  omega

#print axioms Couple.mode

end Torus.Pencil.Fuse.Arbor
