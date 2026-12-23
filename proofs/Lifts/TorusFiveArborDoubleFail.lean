import TorusFiveArborDoubleCycle
import TorusFiveArborDoubleThirty
namespace Torus.Projection.Box.Cycle
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

theorem pentagon30 :Pentagon 30 cap30:=by
  refine ⟨0,1,30,4,48,⟨by decide,0,0,by decide +kernel⟩,
    ⟨by decide,24,6,by decide +kernel⟩,
    ⟨by decide,2,16,by decide +kernel⟩,
    ⟨by decide,5,16,by decide +kernel⟩,
    ⟨by decide,21,0,by decide +kernel⟩⟩

theorem fails :Cap 30 202500 cap30 ∧ Fintype.card (Fin 60)=2*30 ∧
    ¬∃W:Finset (Fin 60),AffineTest 30 1 cap30 W:=by
  have E:Fintype.card (Fin 60)=2*30:=by decide
  exact ⟨cap,E,pentagon30.obstruct (two_test (by decide) cap E)⟩

theorem no_sheet :¬∃W:Finset (Fin 60),Sheet 30 cap30 W:=by
  rintro ⟨W,H⟩
  exact fails.2.2 ⟨W,(all_choices (by decide:0<30)).mpr H⟩

#print axioms pentagon30
#print axioms fails
#print axioms no_sheet

end Torus.Projection.Box.Cycle
