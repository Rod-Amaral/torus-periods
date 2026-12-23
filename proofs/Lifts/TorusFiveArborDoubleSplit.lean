import TorusFiveArborDoubleCross
namespace Torus.Projection.Box.TwoAxes
open Finset Torus.Shear Rigid
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {A B C:Axis ι} {u u₁:A.Play} {v v₁:B.Play} {x y:ℤ}

theorem decomposition (A B:Axis ι) (S:Finset ι) (u:A.Play) (v:B.Play):
    (both A B S u v).card=∑x∈S.image A.mark,(both A B (piece A S x) u v).card:=by
  rw [card_eq_sum_card_fiberwise (s:=both A B S u v) (t:=S.image A.mark) (f:=A.mark)
    (fun _ I=>mem_image_of_mem _ (mem.mp I).1)]
  apply sum_congr rfl
  intro x _
  congr 1
  ext i
  simp only [mem,mem_filter,piece]
  tauto

theorem Stable.other (H:Stable A B S) (K:∀x,¬Positive A B (piece A S x)) (y:ℤ):
    Stable A B (piece B S y):=by
  intro u u₁ v
  rw [decomposition A B _ u v,decomposition A B _ u₁ v]
  apply sum_congr rfl
  intro x _
  have E:piece A (piece B S y) x=piece B (piece A S x) y:=by
    simp only [piece,filter_filter]
    congr 1
    ext
    simp only [and_comm]
  rw [E]
  exact ((H.slice x).cross (K x) y) _ _ _

theorem smallest (A B:Axis ι) (S:Finset ι) (v:B.Play):
    ∃u:A.Play,∀w:A.Play,(both A B S u v).card≤(both A B S w v).card:=by
  let P:=fun n=>∃u:A.Play,(both A B S u v).card=n
  have E:∃n,P n:=⟨_,A.fixed 0,rfl⟩
  obtain ⟨u,Q⟩:=Nat.find_spec E
  exact ⟨u,fun w=>Q.le.trans (Nat.find_min' E (show P _ from ⟨w,rfl⟩))⟩

theorem must_hit (P:Positive A B S) (v:B.Play):
    ∃x,∀u,(both A B (piece A S x) u v).Nonempty:=by
  obtain ⟨u,Q⟩:=smallest A B S v
  obtain ⟨i,X⟩:=P u v
  refine ⟨A.mark i,fun w=>?_⟩
  obtain ⟨g,G⟩:=patch_count A B S (A.mark i) w u
  have T:=G v
  have R:=Q g
  have U:0<(both A B (piece A S (A.mark i)) u v).card:=
    card_pos.mpr ⟨i,mem.mpr ⟨mem_filter.mpr ⟨(mem.mp X).1,rfl⟩,(mem.mp X).2⟩⟩
  exact card_pos.mp (by omega)

theorem right (P:Positive A B S) (H:Stable A B S) (K:∀x,¬Positive A B (piece A S x)):
    ∃y,Good B A (piece B S y):=by
  obtain ⟨y,T⟩:=must_hit P.flip (A.fixed 0)
  have V:=H.other K y
  refine ⟨y,?_,Or.inr V⟩
  apply Positive.flip
  intro u v
  rw [←card_pos,V u (A.fixed 0) v,TwoAxes.flip]
  exact card_pos.mpr (T _)

#print axioms Stable.other
#print axioms right

end Torus.Projection.Box.TwoAxes
