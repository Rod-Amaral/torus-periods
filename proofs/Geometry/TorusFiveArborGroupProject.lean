import TorusFiveArborGroupAnchor
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

theorem compress (co:(r*s).Coprime p)
    (H:Cap (r*p^m) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (E:Ready p a m D f c) (am:a<m):
    ∃σ:ι→κ, Cap (r*p^a) (s*p^(a+D)) (fun i=>f i (σ i)) ∧
      Separated p a D (fun i=>f i (σ i)):=by
  obtain ⟨σ,S⟩:=E.choose am
  refine ⟨σ,?_,S.separated E.bound⟩
  intro i j l ij il jl L
  rcases le_total (c i) (c j) with Q|Q
  · rcases le_total (c i) (c l) with R|R
    · exact fixed co H I E am S ij il jl Q R L
    exact fixed co H I E am S il.symm jl.symm ij R (R.trans Q) (rotateLine (rotateLine L))
  rcases le_total (c j) (c l) with R|R
  · exact fixed co H I E am S jl ij.symm il.symm R Q (rotateLine L)
  exact fixed co H I E am S il.symm jl.symm ij (R.trans Q) R (rotateLine (rotateLine L))

omit [Fact p.Prime] in
theorem Gap.heights (G:Gap p a d A B):¬A.2≡B.2 [ZMOD (p:ℤ)^(a+d)]:=by
  obtain ⟨j,J,_,N⟩:=G
  exact fun T=>N (Int.modEq_iff_dvd.mp (T.of_dvd (pow_dvd_pow _ (by omega:j+d+1≤a+d))))

theorem Separated.size [Fintype ι] (S:Separated p a D g):Fintype.card ι≤p^(a+D):=by
  have B:Function.Injective (fun i=>(↑(g i).2:ZMod (p^(a+D)))):=by
    intro i j E
    by_contra Q
    apply (S i j Q).heights
    rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff]
    exact E
  simpa only [ZMod.card] using Fintype.card_le_of_injective _ B

def Base (r s p a D t:ℕ):Prop:=
  ∃g:Fin t→Point,Cap (r*p^a) (s*p^(a+D)) g ∧ Separated p a D g

theorem Base.size (B:Base r s p a D n):n≤p^(a+D):=by
  obtain ⟨g,_,S⟩:=B
  simpa using S.size

theorem compressBase (co:(r*s).Coprime p) {f:Fin k→κ→Point} {c:Fin k→ℕ}
    (H:Cap (r*p^m) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (E:Ready p a m D f c) (am:a<m):
    Base r s p a D k:=by
  obtain ⟨σ,T,Q⟩:=compress co H I E am
  exact ⟨_,T,Q⟩

#print axioms compress
#print axioms Base.size
#print axioms compressBase

end Torus.Compression
