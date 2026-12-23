import TorusFiveArborBoxMinimum
import TorusFiveArborBoxUnique
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}


def Sheet (m:ℕ) (f:ι→Point) (W:Finset ι):Prop:=
  ∀u:ℤ→ℤ,Local m u → (pick m u f W).card=1

theorem Sheet.count (hm:0<m) {W:Finset ι} (H:Sheet m f W):W.card=m:=by
  let _:NeZero m:=⟨hm.ne'⟩
  have E (c:ZMod m):(pick m (fun _=>0+(c.val:ℤ)) f W).card=1:=H _ (fun _ _ _ _ _=>.refl _)
  have K:=Energy.translate_sum (m:=m) f W (fun _=>0)
  rw [←K]
  simp only [E,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one]

variable [Fintype ι]

/-- At the simultaneous local minima, the split into two sheets is
    unique once the sheet of one point is fixed. -/
theorem two_sheets (hm:0<m) (hn:0<n) (D:Minimal m n)
    (H:Cap m n f) (size:Fintype.card ι=2*m) (i:ι):
    ∃!W:Finset ι,i∈W ∧ Sheet m f W ∧ Sheet m f (univ \ W) ∧ W.card=m ∧
      (univ \ W).card=m:=by
  have J:=at_minimum hm hn D H size
  have A:=two_test hm H size
  obtain ⟨W,Y,T,U⟩:=one hm A J (mem_univ i)
  have B:Sheet m f W:=(all_choices hm).mp U
  have C:Sheet m f (univ \ W):=(all_choices hm).mp (peel (k:=1) A Y U)
  refine ⟨W,⟨T,B,C,B.count hm,C.count hm⟩,?_⟩
  intro V Z
  exact unique hm A J (subset_univ V) Y ((all_choices hm).mpr Z.2.1) U Z.1 T

#print axioms two_sheets

end Box

end Torus.Projection
