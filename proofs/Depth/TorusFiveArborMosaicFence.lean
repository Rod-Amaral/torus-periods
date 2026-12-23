import TorusFiveArborMosaicSwap
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem right_switch {m n:ℕ} {a b c:Point} (L:Line m n a b c):Line m n a c b:=by
  obtain ⟨r,s,z,y,hx,hy,hz,hw⟩:=L
  exact ⟨s,r,z,y,hz,hw,hx,hy⟩

theorem Board.Apart.fence (A:F.Apart d i x y u) (xy:x≠y)
    (X:F.Here i x h P) (Y:F.Here i y h P)
    (S:F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (2^(d+1):ℕ)]):
    F.h (l,x,v) ≡ P [ZMOD (q^h:ℕ)]:=by
  by_contra out
  have il:i≠l:=fun U=>out (U ▸ X _)
  exact (F.ok (i,x,u) (l,x,v) (i,y,u) (by simp [il]) (by simp [xy]) (by simp [xy])
    (chase S A) (right_switch (chase ((Y u).trans (X u).symm)
      (fun e=>out (e.trans (X _)))))).2.1 rfl

theorem Board.intervalExit (odd:2<q) (xy:x≠y)
    (A:F.Here i x h P) (D:F.Here j y h P)
    (S:F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (2^d:ℕ)])
    (ban:∀w,¬F.h (l,y,w) ≡ F.h (i,x,u) [ZMOD (2^d:ℕ)]) (out:¬F.h (l,x,v) ≡ P [ZMOD (q^h:ℕ)])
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
    (chase S (ban z)) T).2.2 rfl


theorem Board.Link.noEscape (Z:F.Link i j x y h P) (odd:2<q) (lt:d<a)
    (gap:F.Apart d i x y u) (S:F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (2^(d+1):ℕ)])
    (out:¬F.h (l,x,v) ≡ P [ZMOD (q^h:ℕ)])
    (ban:∀w,¬F.h (l,y,w) ≡ F.h (i,x,u) [ZMOD (2^(d+1):ℕ)]):False:=by
  obtain ⟨xy,ij,A,B,C,D,N,M,sep⟩:=Z
  have il:i≠l:=fun U=>out (U ▸ A _)
  have jl:j≠l:=fun U=>out (U ▸ C _)
  obtain ⟨r,R,V,W⟩:=Board.intervalExit odd xy A D S ban out jl
  let T:Finset (Fin t):={i,j,l}
  have big:3≤T.card:=by simp [T,ij,il,jl]
  have hi:i∈T:=by simp [T]
  have hj:j∈T:=by simp [T]
  have hl:l∈T:=by simp [T]
  have sync (e:ℕ) (le:e≤d+1):F.Sync T e:=by
    induction e with
    | zero=>intro m _ n _;simp [Int.ModEq]
    | succ d ih=>
      have h:d<a:=by omega
      have H:=ih (by omega)
      have I:=H.pin big h odd hi hj ij xy A B C D N M sep
      have E:F.bit d l v=F.bit d i v:=by
        have L:=digitEq (by decide:0<2) (show d<_ from le) S.symm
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
  exact gap (sync (d+1) le_rfl (i,y,u) hi (i,x,u) hi)

end
end Torus.Duplex.Ridge
