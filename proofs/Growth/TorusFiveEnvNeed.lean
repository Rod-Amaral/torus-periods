import TorusFiveEnvTurn
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

theorem cycle_fits (a b c:Letter) (x y z:ℕ):
    fits a b c x y z=fits a b c y z x:=by
  unfold fits
  congr 1 <;> simp only [mid3,low3,high3] <;> omega

theorem rotate_fits (a b c:Letter) (C:K→ℕ) (t:K) :
    fits a b c (rotate C t 0) (rotate C t 1) (rotate C t 2)=fits a b c (C 0) (C 1) (C 2):=by
  unfold rotate
  rcases digits t with rfl|rfl|rfl
  · simp
  · rw [zero_add,show (1:K)+1=2 by decide,show (2:K)+1=0 by decide]
    exact (cycle_fits a b c _ _ _).symm
  · rw [zero_add,show (1:K)+2=0 by decide,show (2:K)+2=1 by decide]
    exact cycle_fits a b c _ _ _

def Profile (M:Map') (i:K) (a:Letter) := ∃v,∀u,M i u=form a (u-v)

theorem required (G:Admits M C) (A:Profile M 0 a) (B:Profile M 1 b) (D:Profile M 2 c):
    fits a b c (C 0) (C 1) (C 2)=true:=by
  obtain ⟨u,F⟩:=A
  obtain ⟨v,H⟩:=B
  obtain ⟨w,J⟩:=D
  have E:=G.turn u (v-u)
  rw [transform M a b c u v w F H J] at E
  let X(r:K):Cap:=⟨rotate C (v-u) r,Nat.lt_succ_iff.mpr (E.bounded r)⟩
  rw [←rotate_fits a b c C (v-u)]
  exact table a b c _ (X 0) (X 1) (X 2) E.test

theorem classify : ∀x y z:Cap,x.val+y.val+z.val≤3→(x.val=0 ∨ y.val=0 ∨ z.val=0)→
    ∃a:Letter,∃v:K,x.val=form a (0-v) ∧ y.val=form a (1-v) ∧ z.val=form a (2-v):=by
  decide +kernel

theorem profile (M:Map') (i:K) (A:M i 0+M i 1+M i 2≤3)
    (B:M i 0=0 ∨ M i 1=0 ∨ M i 2=0) : ∃a,Profile M i a:=by
  obtain ⟨a,v,f,g,h⟩:=classify ⟨M i 0,by omega⟩ ⟨M i 1,by omega⟩ ⟨M i 2,by omega⟩ A B
  exact ⟨a,v,fun k=>by rcases digits k with rfl|rfl|rfl <;> assumption⟩

#print axioms required
#print axioms profile

end Torus.Pencil.Fuse.Envelope
