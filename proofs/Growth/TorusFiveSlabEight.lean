import TorusFiveSlabThird
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

variable {f g h k':ZMod 3→Fin t} {e:ZMod 3}

theorem Board.ChooseAt.missingAt (X:F.ChooseAt i j x c f) (Y:F.ChooseAt i j y c g)
    (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y)
    (K:k=i ∨ k=j) (L:F.stemAt x k w≠c):
    F.S (k,x,w) ∉ F.restrict3.picks x f:=by
  intro H
  obtain ⟨u,_,U⟩:=mem_image.mp H
  have E:F.h (g u,y,u) ≡ F.h (f u,x,u) [ZMOD (3^(b+1):ℕ)]:=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (X.same Y A B u u).symm
  have N:¬F.h (k,x,w) ≡ F.h (f u,x,u) [ZMOD (3^(b+1):ℕ)]:=fun e=>
    L ((digitEq (by decide:0<3) (Nat.lt_succ_self b) e).trans (X u).2)
  have D:(f u,x,u)≠(k,x,w):=by
    intro W
    rw [W] at N
    exact N (Int.ModEq.refl _)
  have R:=F.ok (f u,x,u) (g u,y,u) (k,x,w) (by simp [xy]) D (by simp [xy.symm])
    (Fair.turned U) (Fair.chase E N)
  change f u≠g u ∧ f u≠k ∧ g u≠k at R
  rcases (X u).1 with e|e <;> rcases (Y u).1 with d|d <;> rcases K with k'|k' <;>
    simp only [e,d,k'] at R <;> tauto


theorem Board.ChooseAt.both (X:F.ChooseAt i j x c f) (Y:F.ChooseAt i j y c g)
    (U:F.ChooseAt i j x e h) (A:F.DuoAt i j x P) (B:F.DuoAt i j y P)
    (xy:x≠y) (ne:c≠e):
    (F.restrict3.picks x f).card+(F.restrict3.picks x h).card≤(F.pool x P).card:=by
  have E:Disjoint (F.restrict3.picks x f) (F.restrict3.picks x h):=by
    apply disjoint_left.mpr
    intro s L H
    obtain ⟨w,_,rfl⟩:=mem_image.mp H
    exact X.missingAt Y A B xy (w:=w) (U w).1 (fun t=>ne (t.symm.trans (U w).2)) L
  rw [←card_union_of_disjoint E]
  apply card_le_card
  intro s H
  rcases mem_union.mp H with H|H
  · obtain ⟨w,_,rfl⟩:=mem_image.mp H
    exact Board.paired_pool xy (A.incl (X w).1) (B.incl (X w).1) w
  obtain ⟨w,_,rfl⟩:=mem_image.mp H
  exact Board.paired_pool xy (A.incl (U w).1) (B.incl (U w).1) w

theorem Board.ChooseAt.eight (X:F.ChooseAt i j x c f) (Y:F.ChooseAt i j y c g)
    (U:F.ChooseAt i j x e h) (V:F.ChooseAt i j y e k')
    (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y) (ne:c≠e):
    8≤(F.pool x P).card+(F.pool y P).card:=by
  have H:=X.both Y U A B xy ne
  have J:=Y.both X V B A xy.symm ne
  have R:=Fair.picked_cost (F:=F.restrict3) (P:=f) (Q:=g) xy
    (fun u=>(X u).1) (fun u=>(Y u).1) (X.same Y A B)
  have S:=Fair.picked_cost (F:=F.restrict3) (P:=h) (Q:=k') xy
    (fun u=>(U u).1) (fun u=>(V u).1) (U.same V A B)
  omega

#print axioms Board.ChooseAt.eight

end
end Torus.Duplex.Ridge
