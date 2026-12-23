import TorusFiveArborMatched
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

def Rows6 (M:Map') := LegalRows (fun _=>6) M

theorem plainIf (S:Site 3 4 B z C) (A:¬Active (root 3 z))
    (W:∀i:K,hits z h i p 2=9):Plain z h:=by
  refine ⟨A,?_⟩
  have E (i:K):z (put h i.val) ≡ p [ZMOD (3:ℤ)^2]:=by
    have D:=hit_all (d:=0) (W i) 0 0
    simpa only [addr,ZMod.val_zero,put_zero] using D
  rintro ⟨s,t,T⟩
  exact T (root_eq (down S.ok.lip ((E s).trans (E t).symm)))

theorem sixRows (S:Site 3 4 B z C) (A:Plain z h) (g:1≤B)
    (W:∀i:K,hits z h i p 2=9) (T:∀i:K,hits z h i p 3=9)
    (E:∀i:K,roomAt z C h i p 1 1<3 ∨ roomAt z C h i p 1 2<3):
    Rows6 (layout z C h p 1):=by
  intro i
  have V:=registerRow S A g (W i)
  rw [T i] at V
  have D:=E i
  have N:¬(roomAt z C h i p 1 1=3 ∧ roomAt z C h i p 1 2=3):=by omega
  simp only [token,show ¬(9:ℕ)=0 by decide,show ¬(9:ℕ)=3 by decide,
    show ¬(9:ℕ)=6 by decide,N,↓reduceIte] at V
  split at V
  · exact V
  exact Bool.noConfusion (show false=true from V)

theorem Couple.otherSix (H:Couple z B C p h i u x y) (J:j=h+1 ∨ j=h-1):
    Rows6 (layout z C j p 1):=by
  have F:=H.credit.start
  have N:j≠h:=by rcases J with rfl|rfl <;> simp
  have W:=H.pair.away j N
  have T:∀i:K,hits z j i p 3=9:=by
    rcases J with rfl|rfl
    · exact (H.credit.large H.pair).1
    exact (H.credit.large H.pair).2
  apply sixRows F.site (plainIf F.site F.block.flat W) (by have:=F.high;omega) W T
  have U:9≤farther z j p 1 1 ∨ 9≤farther z j p 1 2:=by
    have:=H.pair.exception
    rcases J with rfl|rfl
    · simp only [farther,add_sub_cancel_right,show -(1:K)=2 by decide,show -(2:K)=1 by decide]
      omega
    simp only [farther,sub_add_cancel]
    omega
  intro k
  have:=low_fund z C p 1 1
  have:=low_fund z C p 1 2
  unfold roomAt
  rw [split_cost,split_cost]
  omega

theorem Couple.low (H:Couple z B C p h i u x y) (J:j=h+1 ∨ j=h-1):
    bulk z j (augment p 3 u) 4≤18:=by
  have W:=H.otherSix J
  have D:span (loadMap (layout z C j p 1)) u≤18:=by
    unfold span loadMap
    exact Nat.add_le_add (Nat.add_le_add (LegalRows.fit W 0 u) (LegalRows.fit W 1 u))
      (LegalRows.fit W 2 u)
  rw [layoutSize,show (1:ℕ)+2=3 by decide,total_strip] at D
  exact D

#print axioms Couple.low

end Torus.Pencil.Fuse.Arbor
