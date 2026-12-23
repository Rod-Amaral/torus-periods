import TorusFiveArborLockSeparate
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.Contact.escape (Z:F.Contact i j x y h P) (odd:2<q)
    (il:i≠l) (S:F.S (i,x,u)=F.S (l,x,v))
    (R:n<h) (M:F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (q^n:ℕ)])
    (N:dig q (q^n) (F.h (l,x,v))≠dig q (q^n) (F.h (i,x,u))) (eq:k=i ∨ k=l):
    F.Away k y n P:=by
  have C:F.Here i x n P:=fun w=>baseEq R.le (Z.X w)
  have D:=Z.Y
  have xy:=Z.xy
  have L:F.Here j y n P:=fun w=>baseEq R.le (D w)
  apply (L.dichotomy odd k).resolve_left
  intro V
  have Q (w z):dig q (q^n) (F.h (k,y,w))=dig q (q^n) (F.h (k,y,z)):=
    by
      by_cases jk:j=k
      · subst k;exact digitEq (by omega) R ((D w).trans (D z).symm)
      exact ((F.sheet univ y).split odd (mem_univ _) (mem_univ _) jk).calm L V
        (fun a b=>digitEq (by omega) R ((D a).trans (D b).symm)) w z
  let c:=(v-u)/(dig q (q^n) (F.h (l,x,v))-dig q (q^n) (F.h (i,x,u)))
  let z:=u+(dig q (q^n) (F.h (k,y,0))-dig q (q^n) (F.h (i,x,u)))*c
  have T:=Fair.ray (n:=q^(b+1)) (s:=u) (r:=v) (z:=z) (c:=c) M ((V z).trans (C u).symm)
    (by unfold c;field_simp [sub_ne_zero.mpr N]) (by rw [Q z 0];exact add_sub_cancel_left _ _)
  have T₀:=F.ok (i,x,u) (l,x,v) (k,y,z) (by simp [il]) (by simp [xy]) (by simp [xy])
    (Fair.twin S) T
  exact eq.elim (fun a=>T₀.2.1 a.symm) (fun a=>T₀.2.2 a.symm)


theorem Board.Contact.fence (Z:F.Contact i j x y h P) (odd:2<q)
    (S:F.S (i,x,u)=F.S (l,x,v)):F.h (l,x,v) ≡ P [ZMOD (q^h:ℕ)]:=by
  by_contra out
  have il:i≠l:=fun U=>out (U ▸ Z.X _)
  have E:¬F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (q^h:ℕ)]:=fun e=>out (e.trans (Z.X _))
  obtain ⟨r,R,M,N⟩:=Fair.firstDiff E
  have C:F.Here i x r P:=fun w=>baseEq R.le (Z.X w)
  have V:=Z.escape odd il S R M N (k:=l) (.inr rfl)
  have jl:j≠l:=fun e=>V 0 (e ▸ baseEq R.le (Z.Y 0))
  exact Z.separate odd il jl C (fun w=>baseEq R.le (Z.Y w)) (C.transfer (M.trans (C u)) odd)
    (Z.escape odd il S R M N (.inl rfl)) (Z.escape odd il S R M N (.inr rfl)) S

end
end Torus.Duplex.Ridge
