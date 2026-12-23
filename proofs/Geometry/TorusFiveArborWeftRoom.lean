import TorusFiveArborWeftExit
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.pinRoom (odd:2<q) (xy:x≠y)
    (A:F.Here i x h P) (C:F.Here j x h P) (D:F.Here j y h P)
    (N:¬F.Moves i x h) (M:F.Moves j y h)
    (sep:∀u v,dig q (q^h) (F.h (j,y,u))≠dig q (q^h) (F.h (j,x,v)))
    (S:F.S (i,x,u)=F.S (l,x,v)) : F.h (l,x,v) ≡ P [ZMOD (q^h:ℕ)]:=by
  by_contra out
  have il:i≠l:=fun U=>out (U ▸ A _)
  have jl:j≠l:=fun U=>out (U ▸ C _)
  obtain ⟨r,R,V,W⟩:=Board.collisionExit odd xy A D S out jl
  have B:F.Away i y h P:=by
    rcases D.dichotomy odd i with B|B
    · have X:=F.ok (i,x,u) (i,y,u) (l,x,v) (by simp [xy]) (by simp [il])
        (by simp [xy.symm]) (Fair.turned S)
        (chase ((B u).trans (A u).symm) (fun e=>out (e.trans (A _))))
      exact (X.1 rfl).elim
    exact B
  have ij:i≠j:=fun e=>B 0 (e.symm ▸ D _)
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
      have I:=H.pin big h odd hi hj ij xy A B C D N M sep
      have E:F.bit d l v=F.bit d i v:=by
        have L:=digitEq (by decide:0<2) h ((ZMod.intCast_eq_intCast_iff _ _ _).mp S)
        rw [H.matching big h (i,x,u) hi,H.matching big h (l,x,v) hl] at L
        exact L.symm.trans ((I u).1.symm.trans (I v).1)
      have J:=H.bridge big h odd hl hi il.symm xy V W R E
      have Q (m:Ix q t) (hm:m.1∈T):dig 2 (2^d) (F.h m)=F.bit d i 0:=by
        rw [H.matching big h m hm]
        simp only [T,mem_insert,mem_singleton] at hm
        rcases hm with e|e|e
        · rw [e,←(I _).1]
        · rw [e,←(I _).2]
        rw [e,←J,E,←(I _).1]
      intro m hm n hn
      rw [pow_succ]
      exact advance (H m hm n hn) ((Q _ hm).trans (Q _ hn).symm)
  exact il (F.bin_inj xy 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (sync a le_rfl (i,x,0) hi (l,x,0) hl)))

#print axioms Board.pinRoom

end
end Torus.Duplex.Ridge
