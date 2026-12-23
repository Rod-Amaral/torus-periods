import TorusFiveSlabDuo
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

variable {f g:ZMod 3→Fin t}

def Board.restrict3 (F:Board 3 a (b+1) t):Fair.Board a (b+1) t:=⟨F.h,F.ok⟩

theorem Board.ChooseAt.same (X:F.ChooseAt i j x c f) (Y:F.ChooseAt i j y c g)
    (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (u v:ZMod 3):
    F.E (f u,x,u)=F.E (g v,y,v):=
  (A.incl (X u).1).join (B.incl (Y v).1) ((X u).2.trans (Y v).2.symm)

theorem Board.ChooseAt.missing (X:F.ChooseAt i j x c f) (Y:F.ChooseAt i j y c g)
    (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y)
    (K:k=i ∨ k=j) (L:F.stemAt x k 0≠c):
    F.S (k,x,0) ∉ F.restrict3.picks x f:=by
  intro H
  obtain ⟨u,_,U⟩:=mem_image.mp H
  have E:F.h (g u,y,u) ≡ F.h (f u,x,u) [ZMOD (3^(b+1):ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (X.same Y A B u u).symm
  have N:¬F.h (k,x,0) ≡ F.h (f u,x,u) [ZMOD (3^(b+1):ℕ)]:=fun e=>
    L ((digitEq (by decide:0<3) (Nat.lt_succ_self b) e).trans (X u).2)
  have D:(f u,x,u)≠(k,x,(0:ZMod 3)):=by
    intro W
    rw [W] at N
    exact N (Int.ModEq.refl _)
  have R:=F.ok (f u,x,u) (g u,y,u) (k,x,0) (by simp [xy]) D (by simp [xy.symm])
    (Fair.turned U) (Fair.chase E N)
  change f u≠g u ∧ f u≠k ∧ g u≠k at R
  rcases (X u).1 with e|e <;> rcases (Y u).1 with d|d <;> rcases K with k'|k' <;>
    simp only [e,d,k'] at R <;> tauto

theorem Board.ChooseAt.extra (X:F.ChooseAt i j x c f) (Y:F.ChooseAt i j y c g)
    (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y) :
    (F.restrict3.picks x f).card+1≤(F.pool x P).card:=by
  obtain ⟨k,K,L⟩:∃k,(k=i ∨ k=j) ∧ F.stemAt x k 0≠c:=by
    by_cases E:F.stemAt x i 0=c
    · exact ⟨j,.inr rfl,fun e=>A.distinct 0 (E.trans e.symm)⟩
    exact ⟨i,.inl rfl,E⟩
  rw [←card_insert_of_notMem (X.missing Y A B xy K L)]
  apply card_le_card
  intro s S
  rcases mem_insert.mp S with rfl|U
  · exact Board.paired_pool xy (A.incl K) (B.incl K) 0
  obtain ⟨v,_,rfl⟩:=mem_image.mp U
  exact Board.paired_pool xy (A.incl (X v).1) (B.incl (X v).1) v

theorem Board.DuoAt.six (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y):
    6≤(F.pool x P).card+(F.pool y P).card:=by
  obtain ⟨c,f,g,X,Y⟩:=A.meet B
  have R:=Fair.picked_cost (F:=F.restrict3) (P:=f) (Q:=g) xy
    (fun u=>(X u).1) (fun u=>(Y u).1) (X.same Y A B)
  have S:=X.extra Y A B xy
  have T:=Y.extra X B A xy.symm
  omega

#print axioms Board.DuoAt.six

end
end Torus.Duplex.Ridge
