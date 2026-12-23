import TorusFiveArborWeftPin
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.collisionExit (odd:2<q) (xy:x≠y)
    (A:F.Here i x h P) (D:F.Here j y h P)
    (S:F.S (i,x,u)=F.S (l,x,v)) (out:¬F.h (l,x,v) ≡ P [ZMOD (q^h:ℕ)])
    (jl:j≠l) :
    ∃r,F.Here i x r P ∧ F.Here l x r P ∧ F.Away l y r P:=by
  have E:¬F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (q^h:ℕ)]:=fun e=>out (e.trans (A _))
  obtain ⟨r,R,M,N⟩:=Fair.firstDiff E
  have C:F.Here i x r P:=fun w=>baseEq R.le (A w)
  have L:F.Here j y r P:=fun w=>baseEq R.le (D w)
  refine ⟨r,C,C.transfer (M.trans (C u)) odd,(L.dichotomy odd l).resolve_left ?_⟩
  intro V
  have Q (w z):dig q (q^r) (F.h (l,y,w))=dig q (q^r) (F.h (l,y,z)):=
    ((F.sheet univ y).split odd (mem_univ _) (mem_univ _) jl).calm L V
      (fun a b=>digitEq (by omega) R ((D a).trans (D b).symm)) w z
  let c:=(v-u)/(dig q (q^r) (F.h (l,x,v))-dig q (q^r) (F.h (i,x,u)))
  let z:=u+(dig q (q^r) (F.h (l,y,0))-dig q (q^r) (F.h (i,x,u)))*c
  have T:=Fair.ray (n:=q^(b+1)) (s:=u) (r:=v) (z:=z) (c:=c) M ((V z).trans (C u).symm)
    (by unfold c;field_simp [sub_ne_zero.mpr N]) (by rw [Q z 0];exact add_sub_cancel_left _ _)
  have no:i≠l:=fun U=>out (U ▸ A _)
  exact (F.ok (i,x,u) (l,x,v) (l,y,z) (by simp [no]) (by simp [xy]) (by simp [xy])
    (Fair.twin S) T).2.2 rfl

#print axioms Board.collisionExit

end
end Torus.Duplex.Ridge
