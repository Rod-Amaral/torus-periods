import TorusFiveArborDoubleFactors
import TorusFiveArborDoubleFail
namespace Torus.Projection.Box.Cycle.Pattern
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {M:Site→ℕ} {x y z:Item M}

def Always (m:ℕ):Prop:=
  ∀(ι:Type) [Fintype ι] (n:ℕ),0<n → ∀f:ι→Point,Cap m n f → Fintype.card ι=2*m →
    ∃W:Finset ι,Sheet m f W ∧ Sheet m f (univ \ W) ∧ W.card=m ∧ (univ \ W).card=m

def AllLayers (m:ℕ):Prop:=
  ∀(ι:Type) (f:ι→Point) (V:Finset ι) (k:ℕ),AffineTest m k f V → Layers m f k V

theorem of_few (N:0<m) (H:m.primeFactors.card≤2):AllLayers m:=by
  obtain ⟨p,q,a,b,P,Q,C,E⟩:=few N H
  subst m
  exact fun _ _ _ _ T=>TwoAxes.layers P Q C T

theorem AllLayers.always (N:0<m) (H:AllLayers m):Always m:=by
  intro ι _ n _ f T U
  have E:=two_test N T U
  have V:=H _ f univ 2 E
  cases V with
  | @next k V W A B _=>
    have F:Sheet m f W:=(all_choices N).mp B
    have G:Sheet m f (univ \ W):=(all_choices N).mp (peel (k:=1) E A B)
    exact ⟨W,F,G,F.count N,G.count N⟩

theorem counterexample (H:2<m.primeFactors.card) (L:m≤2^h):
    ∃(ι:Type) (I:Fintype ι) (f:ι→Point),@Fintype.card ι I=2*m ∧ Cap m (m^height h) f ∧
      Pentagon m f ∧ ¬∃W:Finset ι,AffineTest m 1 f W:=by
  obtain ⟨M,K,U⟩:=many H
  subst m
  obtain ⟨f,A,P,D⟩:=obstruction K L
  exact ⟨Item M,inferInstance,f,number M,A,P,D⟩

theorem Always.few (N:0<m) (H:Always m):m.primeFactors.card≤2:=by
  by_contra! R
  have B:m≤2^(m.log2+1):=Nat.le_of_lt ((Nat.log2_lt N.ne').mp (Nat.lt_succ_self _))
  obtain ⟨ι,I,f,E,T,_,F⟩:=counterexample R B
  obtain ⟨W,A,_,_,_⟩:=H ι _ (Nat.pow_pos N) f T E
  exact F ⟨W,(all_choices N).mpr A⟩

/-- At every height, every full cap on this width splits into two sheets
    iff the width has at most two distinct prime factors. -/
theorem classification (N:0<m):Always m ↔ m.primeFactors.card≤2:=
  ⟨Always.few N,fun K=>(of_few N K).always N⟩

/-- The same criterion even for exact k-fold incidence, without a cap hypothesis. -/
theorem all_layers (N:0<m):AllLayers m ↔ m.primeFactors.card≤2:=
  ⟨fun K=>(K.always N).few N,of_few N⟩

#print axioms counterexample
#print axioms classification
#print axioms all_layers

end Torus.Projection.Box.Cycle.Pattern
