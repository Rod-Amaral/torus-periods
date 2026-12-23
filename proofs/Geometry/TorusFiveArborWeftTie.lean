import TorusFiveArborWeftRoom
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section

theorem Board.collisionTwo (odd:2<q) (xy:x≠y)
    (A:F.Here i x h P) (D:F.Here j y h P)
    (S:F.S (i,x,u)=F.S (l,x,v)) (out:¬F.h (l,x,v) ≡ P [ZMOD (q^h:ℕ)])
    (ji:j≠i) (jl:j≠l) :
    ∃r,F.Here i x r P ∧ F.Here l x r P ∧ F.Away l y r P ∧ F.Away i y r P:=by
  have E:¬F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (q^h:ℕ)]:=fun e=>out (e.trans (A _))
  obtain ⟨r,R,M,N⟩:=Fair.firstDiff E
  have C:F.Here i x r P:=fun w=>baseEq R.le (A w)
  have L:F.Here j y r P:=fun w=>baseEq R.le (D w)
  refine ⟨r,C,C.transfer (M.trans (C u)) odd,?_⟩
  suffices U:∀k,j≠k → (k=i ∨ k=l) → F.Away k y r P from ⟨U _ jl (.inr rfl),U _ ji (.inl rfl)⟩
  intro k jk K
  apply (L.dichotomy odd k).resolve_left
  intro V
  have Q (w z):dig q (q^r) (F.h (k,y,w))=dig q (q^r) (F.h (k,y,z)):=
    ((F.sheet univ y).split odd (mem_univ _) (mem_univ _) jk).calm L V
      (fun a b=>digitEq (by omega) R ((D a).trans (D b).symm)) w z
  let c:=(v-u)/(dig q (q^r) (F.h (l,x,v))-dig q (q^r) (F.h (i,x,u)))
  let z:=u+(dig q (q^r) (F.h (k,y,0))-dig q (q^r) (F.h (i,x,u)))*c
  have T:=Fair.ray (n:=q^(b+1)) (s:=u) (r:=v) (z:=z) (c:=c) M ((V z).trans (C u).symm)
    (by unfold c;field_simp [sub_ne_zero.mpr N]) (by rw [Q z 0];exact add_sub_cancel_left _ _)
  have no:i≠l:=fun U=>out (U ▸ A _)
  have U:=F.ok (i,x,u) (l,x,v) (k,y,z) (by simp [no]) (by simp [xy]) (by simp [xy])
    (Fair.twin S) T
  exact K.elim (fun e=>U.2.1 e.symm) (fun e=>U.2.2 e.symm)

theorem Board.Sync.commonBit (H:F.Sync T d) (big:3≤T.card) (lt:d<a) (odd:2<q)
    (hi:i∈T) (hj:j∈T) (ne:i≠j) (xy:x≠y)
    (A:F.Here i x h P) (B:F.Away i y h P) (C:F.Here j y h P) (D:F.Away j x h P)
    (E:F.E (i,x,u)=F.E (j,y,u)) (w:ZMod q):F.bit d i w=F.bit d j w:=by
  by_contra Z
  let s:=x-F.bit d i w
  have U:s+F.bit d i w=x:=sub_add_cancel _ _
  have V:s+F.bit d j w=y:=by
    have V:s=y-F.bit d j w:=by
      by_contra R;exact Z ((switch x y _ _ xy).mp R)
    rw [V,sub_add_cancel]
  have S:=H.sheet big lt s
  have X:s+F.bit d i u=x:=S.fixed odd hi hj ne xy A B C U V _
  have Y:s+F.bit d j u=y:=S.fixed odd hj hi ne.symm xy.symm C D A V U _
  exact xy (X.symm.trans ((congrArg (s+·) (H.align odd big lt xy hi hj E)).trans Y))

theorem Board.Sync.commonThree (H:F.Sync T d) (big:3≤T.card) (lt:d<a) (odd:2<q)
    (hi:i∈T) (hj:j∈T) (hl:l∈T) (ij:i≠j) (il:i≠l) (jl:j≠l) (xy:x≠y)
    (A:F.Here i x h P) (B:F.Away i y h P) (C:F.Here j y h P) (D:F.Away j x h P)
    (E:F.E (i,x,w)=F.E (j,y,w))
    (S:F.S (i,x,u)=F.S (l,x,v)) (out:¬F.h (l,x,v) ≡ P [ZMOD (q^h:ℕ)]) :
    ∀z,F.bit d i z=F.bit d i u ∧ F.bit d j z=F.bit d i u ∧ F.bit d l z=F.bit d i u:=by
  obtain ⟨r,R,V,W,M⟩:=Board.collisionTwo odd xy A C S out ij.symm jl
  have R' : F.Here j y r P:=by
    have e:r≤h:=by
      by_contra! L
      exact out (baseEq L.le (V v))
    exact fun z=>baseEq e (C z)
  have link:=H.commonBit big lt odd hi hj ij xy A B C D E
  have pair:F.bit d i u=F.bit d l v:=by
    have L:=digitEq (by decide:0<2) lt ((ZMod.intCast_eq_intCast_iff _ _ _).mp S)
    rwa [H.matching big lt (i,x,u) hi,H.matching big lt (l,x,v) hl] at L
  have J:∀z,F.bit d l v=F.bit d l z:=by
    by_cases c:F.bit d l v=F.bit d i v
    · exact H.bridge big lt odd hl hi il.symm xy V W R c
    let s:=x-F.bit d l v
    have X:s+F.bit d l v=x:=sub_add_cancel _ _
    have Y:s+F.bit d j v=y:=by
      have Q:s=y-F.bit d j v:=by
        by_contra n
        exact c (((switch x y _ _ xy).mp n).trans (link v).symm)
      rw [Q,sub_add_cancel]
    intro z
    have U:s+F.bit d l z=x:=(H.sheet big lt s).fixed odd hl hj jl.symm xy V W R' X Y z
    exact add_left_cancel (X.trans U.symm)
  have L:=H.bridge big lt odd hi hl il xy R M V (pair.trans (J _))
  intro z
  exact ⟨(L z).symm,((link _).symm.trans (L z).symm),((J z).symm.trans pair.symm)⟩

#print axioms Board.Sync.commonThree

end
end Torus.Duplex.Ridge
