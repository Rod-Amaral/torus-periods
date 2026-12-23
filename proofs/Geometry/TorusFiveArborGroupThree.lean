import TorusFiveArborGroupApart
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

variable {x y t:Fin (p^k)}

theorem exactFlat (L:Line m n A B C):Flat (m:ℤ) (n:ℤ) A B C:=by
  obtain ⟨i,j,u,v,hx,hy,kx,ky⟩:=L
  exact ⟨i*u,i*v,j*u,j*v,hx.symm,hy.symm,kx.symm,ky.symm,by ring⟩

theorem smaller {u v w t:ℤ} (S:u∣w) (T:v∣t) (L:Flat w t A B C):Flat u v A B C:=by
  obtain ⟨X,Y,Z,W,M,N,Q,R,F⟩:=L
  exact ⟨X,Y,Z,W,M.of_dvd S,N.of_dvd T,Q.of_dvd S,R.of_dvd T,F⟩

omit [Fact p.Prime] in
theorem withinGroup (hr:0<r) (hs:0<s) (hp:0<p) (W:Feasible p k h z)
    (xy:x≠y) (xt:x≠t) (yt:y≠t):
    ¬Flat ((r:ℤ)*p^(a+k)) ((s:ℤ)*p^(a+D+h))
      (extend r s p a D k g z i x) (extend r s p a D k g z i y) (extend r s p a D k g z i t):=by
  intro L
  have P:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr hp.ne'
  have R:(r:ℤ)*p^a≠0:=mul_ne_zero (Int.natCast_ne_zero.mpr hr.ne') (pow_ne_zero _ P)
  have S:(s:ℤ)*p^(a+D)≠0:=mul_ne_zero (Int.natCast_ne_zero.mpr hs.ne') (pow_ne_zero _ P)
  apply W.free _ x.isLt _ y.isLt _ t.isLt (fun h=>xy (Fin.ext h))
    (fun h=>xt (Fin.ext h)) (fun h=>yt (Fin.ext h))
  apply Digits.Flat.line
  rw [Nat.cast_pow,Nat.cast_pow]
  rw [pow_add _ a k,pow_add _ (a+D) h,←mul_assoc,←mul_assoc (s:ℤ)] at L
  apply shrink R S L <;>simp [extend,Tree.pt,mul_sub]

omit [Fact p.Prime] in
theorem otherGroups (G:Cap (r*p^a) (s*p^(a+D)) g) (ij:i≠j) (il:i≠l) (jl:j≠l):
    ¬Flat ((r:ℤ)*p^(a+k)) ((s:ℤ)*p^(a+D+h))
      (extend r s p a D k g z i x) (extend r s p a D k g z j y) (extend r s p a D k g z l t):=by
  intro L
  have K (i:ι) (x:Fin (p^k)):
      (extend r s p a D k g z i x).1≡(g i).1 [ZMOD (r*p^a:ℕ)] ∧
      (extend r s p a D k g z i x).2≡(g i).2 [ZMOD (s*p^(a+D):ℕ)]:=by
    simp [extend,Nat.cast_pow]
  apply G i j l ij il jl
  apply line_congr (K i x).1 (K i x).2 (K j y).1 (K j y).2 (K l t).1 (K l t).2
  apply Digits.Flat.line
  simp only [Nat.cast_mul,Nat.cast_pow]
  exact smaller (mul_dvd_mul_left _ (pow_dvd_pow _ (by omega:a≤a+k)))
    (mul_dvd_mul_left _ (pow_dvd_pow _ (by omega:a+D≤a+D+h))) L

#print axioms withinGroup
#print axioms otherGroups

end Torus.Compression
