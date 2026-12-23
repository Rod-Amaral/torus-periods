import TorusFiveSlabPick
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

structure Board.DuoAt (F:Board 3 a (b+1) t) (i j:Fin t) (x:ZMod 2) (P:ZMod (3^b)):Prop where
  ne:i≠j
  left:F.Inside i x P
  right:F.Inside j x P

theorem Board.DuoAt.incl (A:F.DuoAt i j x P) (K:k=i ∨ k=j):F.Inside k x P:=
  K.elim (fun e=>e.symm ▸ A.left) (fun e=>e.symm ▸ A.right)

theorem Board.DuoAt.distinct (A:F.DuoAt i j x P) (u:ZMod 3):F.stemAt x i u≠F.stemAt x j u:=
  fun e=>A.ne (Board.stem_inj A.left A.right e)

theorem Board.DuoAt.invariant (A:F.DuoAt i j x P) (u v:ZMod 3):
    (F.stemAt x i u=F.stemAt x i v ∨ F.stemAt x i u=F.stemAt x j v) ∧
    (F.stemAt x j u=F.stemAt x i v ∨ F.stemAt x j u=F.stemAt x j v):=by
  obtain ⟨d,D,_,N,C,B⟩:=(F.sheet univ x).split (by decide) (mem_univ i) (mem_univ j) A.ne
  have E:b≤d:=by
    by_contra! h
    exact N 0 (digitEq (by decide) h ((Board.inside_iff.mp A.left 0).trans
      (Board.inside_iff.mp A.right 0).symm))
  rw [show d=b by omega] at B C
  exact ⟨B u v,C u v⟩

def Board.ChooseAt (F:Board 3 a (b+1) t) (i j:Fin t) (x:ZMod 2) (c:ZMod 3) (f:ZMod 3→Fin t):=
    ∀u,(f u=i ∨ f u=j) ∧ F.stemAt x (f u) u=c

theorem Board.DuoAt.chooseAt (A:F.DuoAt i j x P) (H:F.stemAt x i 0=c ∨ F.stemAt x j 0=c) :
    ∃f,F.ChooseAt i j x c f:=by
  have Q (u:ZMod 3):∃k,(k=i ∨ k=j) ∧ F.stemAt x k u=c:=by
    have L:F.stemAt x i u=c ∨ F.stemAt x j u=c:=by
      rcases H with rfl|rfl
      · exact (A.invariant 0 u).1.imp Eq.symm Eq.symm
      exact (A.invariant 0 u).2.imp Eq.symm Eq.symm
    exact L.elim (fun e=>⟨i,.inl rfl,e⟩) (fun e=>⟨j,.inr rfl,e⟩)
  exact Classical.axiomOfChoice Q

theorem meet_two : ∀u v w s:ZMod 3,u≠v → w≠s → ∃c:ZMod 3,(u=c ∨ v=c) ∧ (w=c ∨ s=c):=by
  decide +kernel

theorem Board.DuoAt.meet (A:F.DuoAt i j x P) (B:F.DuoAt i j y P):
    ∃c f g,F.ChooseAt i j x c f ∧ F.ChooseAt i j y c g:=by
  obtain ⟨c,X,Y⟩:=meet_two _ _ _ _ (A.distinct 0) (B.distinct 0)
  obtain ⟨f,H⟩:=A.chooseAt X
  obtain ⟨g,G⟩:=B.chooseAt Y
  exact ⟨c,f,g,H,G⟩

#print axioms Board.DuoAt.meet

end
end Torus.Duplex.Ridge
