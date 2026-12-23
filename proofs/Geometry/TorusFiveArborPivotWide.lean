import TorusFiveArborPivotGraph
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

def Wide (p a:ℕ) (A B C:Point):Prop:=
  ∃j<a,Exact p j (B.1-A.1) ∧ (p:ℤ)^j∣C.1-A.1

theorem Wide.first (W:Wide p a A B C) (G:Gap p a D A B)
    (L:Line (p^a) (p^(a+D)) A B C):First p A B C:=by
  obtain ⟨j,J,E,K⟩:=W
  obtain ⟨r,t,U,V,P,Q,R,T⟩:=L
  simp only [Int.natCast_pow] at P Q R T
  intro h H
  have B:h≤a+D:=le_of_not_gt (fun M=>G.heights (Int.modEq_iff_dvd.mpr
    ((pow_dvd_pow _ M.le).trans H)))
  have F:Exact p j (r*U):=⟨(P.of_dvd (pow_dvd_pow _ J.le)).dvd_iff.mp E.1,
    mt (P.of_dvd (pow_dvd_pow _ J)).dvd_iff.mpr E.2⟩
  apply (T.of_dvd (pow_dvd_pow _ B)).dvd_iff.mpr
  apply remove F
  rw [pow_add,show t*V*(r*U)=r*V*(t*U) by ring]
  exact mul_dvd_mul ((Q.of_dvd (pow_dvd_pow _ B)).dvd_iff.mp H)
    ((R.of_dvd (pow_dvd_pow _ J.le)).dvd_iff.mp K)

omit [Fact p.Prime] in
theorem wide_of_unit (ha:0<a) (N:¬(p:ℤ)∣B.1-A.1):Wide p a A B C:=
  ⟨0,ha,⟨by simp,by simpa only [zero_add,pow_one] using N⟩,by simp⟩

def AllowedEdge (p a:ℕ) (A B C:Point):Prop:=First p A B C ∨ Wide p a A B C

theorem AllowedEdge.first (W:AllowedEdge p a A B C) (G:Gap p a D A B)
    (L:Line (p^a) (p^(a+D)) A B C):First p A B C:=
  W.elim id fun H=>H.first G L

theorem forks (L:Line (p^a) (p^(a+D)) (g i) (g j) (g l))
    (S:Separated p a D g) (ij:i≠j) (il:i≠l) (jl:j≠l)
    (A:Bad p a g c i j → AllowedEdge p a (g i) (g j) (g l))
    (B:Bad p a g c j l → AllowedEdge p a (g j) (g l) (g i))
    (C:Bad p a g c l i → AllowedEdge p a (g l) (g i) (g j))
    (T:Bad p a g c i j → Bad p a g c j l → ¬Bad p a g c l i):
    Turns p a g c i j l:=by
  by_contra N
  obtain ⟨U,V,W⟩:=triangle N (fun E=>(A E).first (S _ _ ij) L)
    (fun E=>(B E).first (S _ _ jl) (rotateLine L))
    (fun E=>(C E).first (S _ _ il.symm) (rotateLine (rotateLine L)))
  exact T U V W

#print axioms forks

end Pivot

end Torus.Compression
