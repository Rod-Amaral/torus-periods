import TorusFiveArborTiltSumHits
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Law
variable {M:Type} [AddCommGroup M] {w:ι→M} {u:ℤ→ℤ} {S:AddSubgroup M}

theorem Straight.pencil (H:Straight m f w V S) (x y:ℤ):
    (∑i∈V,hits m ((f i).1-x) ((f i).2-y) • w i)∈S:=by
  simp only [←beam_weight]
  rw [sum_comm]
  apply S.sum_mem
  intro t _
  have E (i:ι):(f i).1-x ≡ (t.val:ℤ)*((f i).2-y) [ZMOD m] ↔
      (f i).1 ≡ (t.val:ℤ)*(f i).2+(x-(t.val:ℤ)*y) [ZMOD m]:=by
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
    ring_nf
  have K:=H t.val (x-t.val*y)
  rw [response_eq] at K
  simp only [E]
  exact K

theorem Straight.slide [NeZero m] (H:Straight m f w V S) (U:Local m u):
    (∑z:ZMod m,∑i∈V,hits m ((f i).1-u (f i).2) z.val • w i)∈S:=by
  rw [sum_comm]
  simp only [←sum_smul,←total_hits U]
  simp only [sum_smul]
  rw [sum_comm]
  exact S.sum_mem fun z _=>H.pencil (u z.val) z.val

theorem slice_eq (hm:0<m) (w:ι→M) (f:ι→Point) (V:Finset ι) (u:ℤ→ℤ) (z:ℤ):
    (∑i∈V,hits m ((f i).1-u (f i).2) z • w i)=z.gcd m • response (z.gcd m) u f w V:=by
  rw [response_eq,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [hits_eq hm]
  simp only [←Int.modEq_iff_dvd,ite_smul,smul_ite,zero_smul,smul_zero]
  have E:u (f i).2 ≡ (f i).1 [ZMOD ↑(z.gcd m)] ↔ (f i).1 ≡ u (f i).2 [ZMOD ↑(z.gcd m)]:=
    ⟨Int.ModEq.symm,Int.ModEq.symm⟩
  simp only [E]

theorem Straight.trace [NeZero m] (H:Straight m f w V S) (U:Local m u):
    (∑z:ZMod m,(z.val:ℤ).gcd m • response ((z.val:ℤ).gcd m) u f w V)∈S:=by
  have K:=H.slide U
  simp only [slice_eq (NeZero.pos m)] at K
  exact K

#print axioms Straight.trace

end Law

end Torus.Projection
