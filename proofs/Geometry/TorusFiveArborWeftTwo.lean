import TorusFiveArborWeftFour
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (3^b)} {c f:ZMod 3} {r:ZMod (2^a)}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

variable {g h m n:ZMod 3→Fin t}
theorem Board.ChooseAt.reject {f:ZMod 3→Fin t} (X:F.ChooseAt i j x c f) (Y:F.ChooseAt i j y c g)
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


theorem Board.ChooseAt.grant (X:F.ChooseAt i j x c g)
    (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y):
    F.restrict3.picks x g ⊆ F.pool x P:=by
  intro r H
  obtain ⟨v,_,rfl⟩:=mem_image.mp H
  exact Board.paired_pool xy (A.incl (X v).1) (B.incl (X v).1) v

theorem Board.ChooseAt.pay (X:F.ChooseAt i j x c g) (Y:F.ChooseAt i j y c h)
    (Z:F.ChooseAt i j x f m) (A:F.DuoAt i j x P) (B:F.DuoAt i j y P)
    (xy:x≠y) (ne:f≠c):
    (F.restrict3.picks x g).card+(F.restrict3.picks x m).card≤(F.pool x P).card:=by
  have D:Disjoint (F.restrict3.picks x g) (F.restrict3.picks x m):=by
    apply disjoint_left.mpr
    intro r U V
    obtain ⟨v,_,rfl⟩:=mem_image.mp V
    exact X.reject (w:=v) Y A B xy (Z v).1 (fun e=>ne ((Z v).2.symm.trans e)) U
  rw [←card_union_of_disjoint D]
  exact card_le_card (union_subset (X.grant A B xy) (Z.grant A B xy))

theorem Board.DuoAt.both (A:F.DuoAt i j x P) (B:F.DuoAt i j y P) (xy:x≠y)
    (X:F.ChooseAt i j x c g) (Y:F.ChooseAt i j y c h)
    (Z:F.ChooseAt i j x f m) (W:F.ChooseAt i j y f n) (ne:f≠c):
    8≤(F.pool x P).card+(F.pool y P).card:=by
  have R:=Fair.picked_cost (F:=F.restrict3) (P:=g) (Q:=h) xy
    (fun u=>(X u).1) (fun u=>(Y u).1) (X.same Y A B)
  have L:=Fair.picked_cost (F:=F.restrict3) (P:=m) (Q:=n) xy
    (fun u=>(Z u).1) (fun u=>(W u).1) (Z.same W A B)
  have:=X.pay Y Z A B xy ne
  have:=Y.pay X W B A xy.symm ne
  omega

#print axioms Board.DuoAt.both

end
end Torus.Duplex.Ridge
