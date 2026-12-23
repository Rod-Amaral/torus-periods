import TorusFiveArborWeftTie
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.matchRoom (odd:2<q) (xy:x≠y)
    (A:F.Here i x h P) (B:F.Away i y h P) (C:F.Here j y h P) (D:F.Away j x h P)
    (E:F.E (i,x,w)=F.E (j,y,w))
    (S:F.S (i,x,u)=F.S (l,x,v)) : F.h (l,x,v) ≡ P [ZMOD (q^h:ℕ)]:=by
  by_contra out
  have il:i≠l:=fun U=>out (U ▸ A _)
  have ij:i≠j:=fun e=>B 0 (e.symm ▸ C _)
  have jl:j≠l:=by
    intro W
    subst l
    have X:=F.ok (i,x,u) (j,y,u) (j,x,v) (by simp [xy]) (by simp [ij])
      (by simp [xy.symm]) (Fair.turned S)
      (chase ((C u).trans (A u).symm) (fun e=>out (e.trans (A _))))
    exact X.2.2 rfl
  let T:Finset (Fin t):={i,j,l}
  have big:3≤T.card:=by simp [T,ij,il,jl]
  have hi:i∈T:=by simp [T]
  have hj:j∈T:=by simp [T]
  have hl:l∈T:=by simp [T]
  have sync (d:ℕ) (h:d≤a):F.Sync T d:=by
    induction d with
    | zero=>intro m _ n _;simp [Int.ModEq]
    | succ d ih=>
      have H:=ih (by omega)
      have I:=H.commonThree big h odd hi hj hl ij il jl xy A B C D E S out
      have Q (m:Ix q t) (hm:m.1∈T):dig 2 (2^d) (F.h m)=F.bit d i u:=by
        rw [H.matching big h m hm]
        simp only [T,mem_insert,mem_singleton] at hm
        rcases hm with e|e|e
        · rw [e,(I _).1]
        · rw [e,(I _).2.1]
        rw [e,(I _).2.2]
      intro m hm n hn
      rw [pow_succ]
      exact advance (H m hm n hn) ((Q _ hm).trans (Q _ hn).symm)
  exact il (F.bin_inj xy 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (sync a le_rfl (i,x,0) hi (l,x,0) hl)))


#print axioms Board.matchRoom

end
end Torus.Duplex.Ridge
