import TorusFiveArborPivotBest
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Rows
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {c₀:Fin (p^a)→ℕ}

variable {e:ℕ→ℕ} {σ:Fin (p^a)→Fin (p^k)}

theorem works_iff (ha:0<a) (hk:0<k) (kh:k≤h):
    (∃z,Feasible p (a+k) (a+(d+1)+h) z ∧ Works p a (a+k) (d+1) z) ∧ heightIndex p k≤h ↔
      Splits p a k (d+1) (a+(d+1)+h):=by
  constructor
  · rintro ⟨⟨z,H,E⟩,L⟩
    exact (splitting hk kh).mpr ⟨E.block ha H,L⟩
  intro T
  obtain ⟨⟨z,H,Q⟩,S⟩:=(choice_iff hk kh).mpr T
  exact ⟨⟨z,H,ofChoices H.lip (by omega) Q⟩,S⟩

theorem pivot729 :
    (∃z,Feasible 3 6 14 z ∧ Works 3 5 6 7 z) ↔
      ∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0:=by
  constructor
  · rintro ⟨z,H,U⟩
    exact (block_iff (d:=6)).mp (U.block (k:=1) (by decide) H)
  intro Q
  obtain ⟨z,H,E⟩:=choice729.mpr Q
  exact ⟨z,H,ofChoices H.lip (by decide) (not_not.mp (mt (covered_iff (by decide) H).mpr E))⟩

theorem repeat729 (H:Feasible 3 6 14 z) (U:Works 3 5 6 7 z):
    exactFormula 729=4782969 ∧ ∀n,∀k,0<k → heightIndex 3 (n*5+k)≤n*12+heightIndex 3 k:=by
  obtain ⟨w,W,_,Q⟩:=pivot729.mp ⟨z,H,U⟩
  exact shorter729 W Q

def Obstruction (p a:ℕ) (w:ℕ→ℤ) (e:ℕ→ℕ):Prop:=
  (∃x<p^a,∃y<p^a,x≠y ∧ Clash p a w e x y ∧ x≡y [MOD p]) ∨
  (∃x<p^a,∃y<p^a,∃l<p^a,x≠y ∧ x≠l ∧ y≠l ∧
    Clash p a w e x y ∧ Clash p a w e y l ∧ Clash p a w e l x)

omit [Fact p.Prime] in
theorem obstruction (L:Lip p z) (V:Lip p w)
    (Q:∀x<p^a,∃u<p^m,x≡u [MOD p^a] ∧ w x=z u)
    (S:Short p a D w) (N:¬Works p a m D z):
    Obstruction p a w (best p a m D z):=by
  by_contra K
  apply N
  refine ⟨w,best p a m D z,V,Q,fun _ _=>(strongest L _).1,
    fun _ _=>(strongest L _).2.1,S,?_,?_⟩
  · intro i I j J ij A B
    exact K (.inl ⟨i,I,j,J,ij,A,B⟩)
  intro i I j J l T ij il jl A B C
  exact K (.inr ⟨i,I,j,J,l,T,ij,il,jl,A,B,C⟩)

theorem obstruction729 (H:Feasible 3 6 14 z)
    (N:¬∃z,Feasible 3 5 12 z ∧ ∃s:ZMod 3,∀x<243,load 5 6 s z x=0)
    (V:Lip 3 w) (Q:∀x<243,∃u<729,x≡u [MOD 243] ∧ w x=z u) (S:Short 3 5 7 w):
    Obstruction 3 5 w (best 3 5 6 7 z):=
  obstruction H.lip V Q S (fun W=>N (pivot729.mp ⟨z,H,W⟩))

#print axioms works_iff
#print axioms repeat729
#print axioms obstruction729

end Rows

end Pivot

end Torus.Compression
