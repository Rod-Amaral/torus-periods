import TorusFiveArborPackFormula
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

omit [Fact p.Prime] in
theorem realizeColumns (co:(r*s).Coprime p) (G:Cap r s g) (cols:ι→ℤ) (a b:ℕ):
    ∃q:ι→Point,Cap (r*p^a) (s*p^b) q ∧
      (∀i,(q i).1≡cols i [ZMOD (p:ℤ)^a]) ∧ (∀i,(q i).2≡0 [ZMOD (p:ℤ)^b]):=by
  have K:=(co.pow_right a).mul_right (co.pow_right b)
  choose q X Y V W using (fun i=>glue K (g i) (cols i,0))
  refine ⟨q,?_,fun i=>by rw [←Int.natCast_pow];exact V i,
    fun i=>by rw [←Int.natCast_pow];exact W i⟩
  intro i j l ij il jl H
  exact G _ _ _ ij il jl (line_congr (X i) (Y i) (X j) (Y j) (X l) (Y l)
    (((Torus.split K _ _ _).mp H).1))

theorem force (ha:0<a) (H:Recode r s p a b (b+d) g)
    (Q:∀i,(g i).1≡cols i [ZMOD (p:ℤ)^a]) (T:∀i,(g i).2≡0 [ZMOD (p:ℤ)^b]):
    Fits p a S cols (p^d):=by
  obtain ⟨W,R,_,F⟩:=H
  have I (i:ι):(p:ℤ)^b∣W i:=by
    have B:W i≡0 [ZMOD (p:ℤ)^b]:=by
      refine Int.ModEq.trans ?_ (T i)
      rw [←Int.natCast_pow]
      exact (R i).of_dvd (Int.ofNat_dvd.mpr (dvd_mul_left _ _))
    simpa using Int.modEq_iff_dvd.mp B.symm
  choose L K using I
  apply packed_iff.mpr
  apply (label_iff ha).mp
  refine ⟨L,?_⟩
  intro i _ j _ ij
  have G:=(F i j ij).change (C:=(cols j,W j)) (Q j) (Int.ModEq.refl _)
  have A:=(G.symm.change (C:=(cols i,W i)) (Q i) (Int.ModEq.refl _)).symm
  apply (scaleGap (b:=b) 0).mp
  simpa only [zero_add,K] using A

#print axioms force

end Packing

end Torus.Compression
