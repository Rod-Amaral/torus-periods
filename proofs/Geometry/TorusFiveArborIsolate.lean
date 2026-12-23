import TorusFiveArborDual
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem Family.onlyOne (F:Family z B C p) (L:leads z p i u) (G:fifthClass z p i u):
    firstClass z p (i+1) u ∧ firstClass z p (i-1) u:=by
  obtain ⟨X,Y,_⟩:=F.due L
  have P {x y:ℕ}:= (F.level i).rejectAt (x:=x) (y:=y) F.high G.1 (by decide) (by decide) (by decide) (by decide)
  unfold passX at X
  unfold passY at Y
  rcases F.dual (F.commonAt L (i+1)) with D|D <;>
    rcases F.dual (F.commonAt L (i-1)) with E|E
  · exact ⟨D,E⟩
  · have:=D.2
    have:=E.2
    exact (P (x:=4) (y:=4) (by omega) (by omega) test54 test54).elim
  · have:=D.2
    have:=E.2
    exact (P (x:=4) (y:=4) (by omega) (by omega) test54 test54).elim
  have:=D.2
  have:=E.2
  exact (P (x:=8) (y:=8) (by omega) (by omega) test58 test58).elim

theorem Family.isolate (F:Family z B C p):
    ∃i u:K, leads z p i u ∧ (firstClass z p i u ∨ fifthClass z p i u) ∧
      loss (child z i) (next4 z C i) (augment p 2 u) 1=0 ∧
      loss (child z i) (next4 z C i) (augment p 2 u) 2=0:=by
  obtain ⟨u,T⟩:=(F.level 0).location
  obtain ⟨i,U,V⟩:∃i:K,firstClass z p (i+1) u ∧ firstClass z p (i-1) u:=by
    by_cases E:∃i:K,fifthClass z p i u
    · obtain ⟨i,P⟩:=E
      exact ⟨i,F.onlyOne (F.commonAt T i) P⟩
    push Not at E
    have P (i:K):firstClass z p i u:=(F.dual (F.commonAt T i)).resolve_right (E i)
    exact ⟨0,P _,P _⟩
  have L:=F.commonAt T i
  obtain ⟨X,Y,_⟩:=F.due L
  refine ⟨i,u,L,F.dual L,?_,?_⟩
  · rw [X,passX,U.2.1,V.2.2]
  rw [Y,passY,U.2.2,V.2.1]

#print axioms Family.isolate

end Torus.Pencil.Fuse.Arbor
