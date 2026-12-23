import TorusFiveArborDoubleScan
namespace Torus.Projection.Box.Cycle
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

def Edge (m:ℕ) (f:ι→Point) (i j:ι):Prop:=
  i≠j ∧ ∃t c:ℤ, (f i).1 ≡ t*(f i).2+c [ZMOD m] ∧ (f j).1 ≡ t*(f j).2+c [ZMOD m]

theorem Edge.diff (E:Edge m f i j) (H:AffineTest m 1 f W) (I:i∈W):j∉W:=by
  obtain ⟨K,t,c,A,B⟩:=E
  intro J
  exact K (card_le_one.mp (H t c).le _ (mem_filter.mpr ⟨I,A⟩) _ (mem_filter.mpr ⟨J,B⟩))

theorem Edge.opposite [Fintype ι] (E:Edge m f i j)
    (H:AffineTest m 1 f W) (T:AffineTest m 1 f (univ \ W)):i∈W ↔ j∉W:=by
  refine ⟨E.diff H,fun J=>?_⟩
  by_contra I
  exact E.diff T (mem_sdiff.mpr ⟨mem_univ _,I⟩) (mem_sdiff.mpr ⟨mem_univ _,J⟩)

def Pentagon (m:ℕ) (f:ι→Point):Prop:=
  ∃i j l x y,Edge m f i j ∧ Edge m f j l ∧ Edge m f l x ∧ Edge m f x y ∧ Edge m f y i

theorem Pentagon.obstruct [Fintype ι] (P:Pentagon m f)
    (H:AffineTest m 2 f univ):¬∃W:Finset ι,AffineTest m 1 f W:=by
  rintro ⟨W,A⟩
  have B:=peel (k:=1) H (subset_univ W) A
  obtain ⟨i,j,l,x,y,C,D,E,F,G⟩:=P
  have I:=C.opposite A B
  rw [D.opposite A B,E.opposite A B,F.opposite A B,G.opposite A B] at I
  tauto

#print axioms Pentagon.obstruct

end Torus.Projection.Box.Cycle
