import TorusFiveArborGroupThree
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

variable {x y t:Fin (p^k)}

theorem twoGroups (co:r.Coprime p) (L:Lip p z) (kh:k≤h)
    (S:Separated p a D g) (xy:x≠y) (ij:i≠j):
    ¬Flat ((r:ℤ)*p^(a+k)) ((s:ℤ)*p^(a+D+h))
      (extend r s p a D k g z i x) (extend r s p a D k g z i y) (extend r s p a D k g z j t):=by
  intro T
  have K:=extendedGroup (g:=g) (a:=a) (D:=D) (k:=k) (s:=s) co L i
  exact K.apart (by omega) (by omega:a+k+D≤a+D+h) (extend_ne co xy)
    (extend_gap (y:=t) S ij) (smaller (dvd_mul_left _ _) (dvd_mul_left _ _) T)

theorem expand (co:r.Coprime p) (hr:0<r) (hs:0<s) (kh:k≤h)
    (G:Cap (r*p^a) (s*p^(a+D)) g) (S:Separated p a D g) (W:Feasible p k h z):
    Cap (r*p^(a+k)) (s*p^(a+D+h)) (Function.uncurry (extend r s p a D k g z)):=by
  rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,t⟩ ij il jl L
  have T:=exactFlat L
  simp only [Function.uncurry,Nat.cast_mul,Nat.cast_pow] at T
  by_cases X:i=j
  · subst j
    have N:x≠y:=by rintro rfl;exact ij rfl
    by_cases Y:i=l
    · subst l
      exact withinGroup hr hs (prime p).pos W N (by rintro rfl;exact il rfl)
        (by rintro rfl;exact jl rfl) T
    exact twoGroups co W.lip kh S N Y T
  by_cases Y:i=l
  · subst l
    exact twoGroups co W.lip kh S (by rintro rfl;exact il rfl) X T.swap
  by_cases Z:j=l
  · subst l
    exact twoGroups co W.lip kh S (by rintro rfl;exact jl rfl) (Ne.symm X) T.rotate
  exact otherGroups G X Y Z T

theorem extendedReady (co:r.Coprime p) (L:Lip p z) (S:Separated p a D g):
    Ready p a (a+k) D (extend r s p a D k g z) (fun _=>D):=by
  have X:Fin (p^k):=⟨0,Nat.pow_pos (prime p).pos⟩
  exact ⟨fun _=>le_rfl,extendedGroup co L,
    fun _=>⟨X,fun _ ij _=>⟨X,extend_gap S ij⟩⟩⟩

#print axioms expand
#print axioms extendedReady

end Torus.Compression
