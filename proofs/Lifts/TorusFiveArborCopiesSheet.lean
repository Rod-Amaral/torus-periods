import TorusFiveArborDoubleBorder
namespace Torus.Projection.Box.Copies
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {g:κ→Finset ι} {S T:Finset κ} {V W:Finset ι} {i j l:κ}

structure Family (m n:ℕ) (f:ι→Point) (g:κ→Finset ι) (S:Finset κ):Prop where
  size:∀i∈S,(g i).card=m
  split:∀i∈S,∀j∈S,i≠j → Disjoint (g i) (g j)
  free:∀i∈S,∀j∈S,i≠j → safe m n f (g i∪g j)

theorem Family.sum (N:0<m) (H:Family m n f g S) (I:i∈S) (J:j∈S) (D:i≠j) (u v:ℤ):
    (pick m (fun y=>u*y+v) f (g i)).card+(pick m (fun y=>u*y+v) f (g j)).card=2:=by
  have K:=H.split i I j J D
  have B:=(H.free i I j J D).fullTest N (by
    rw [card_union_of_disjoint K,H.size i I,H.size j J,mul_two]) u v
  unfold pick at *
  rwa [filter_union,card_union_of_disjoint
    (K.mono (filter_subset _ _) (filter_subset _ _))] at B

theorem Family.sheet (N:0<m) (H:Family m n f g S) (K:2<S.card) (I:i∈S):
    Sheet m f (g i):=by
  apply (all_choices N).mp
  have X:1<(S.erase i).card:=by rw [card_erase_of_mem I];omega
  obtain ⟨j,J,l,L,E⟩:=one_lt_card.mp X
  obtain ⟨U,Y⟩:=mem_erase.mp J
  obtain ⟨V,Z⟩:=mem_erase.mp L
  intro u v
  have A:=H.sum N I Y U.symm u v
  have B:=H.sum N I Z V.symm u v
  have C:=H.sum N Y Z E u v
  omega

theorem Family.constant (ha:0<a) (H:Family (p^a) n f g S) (K:2<S.card) (I:i∈S)
    {x y:ι} (X:x∈g i) (Y:y∈g i):label f p x=label f p y:=by
  have P:=prime p
  have N:=Nat.one_lt_pow ha.ne' P.one_lt
  by_contra D
  apply (H.sheet (by omega) K I).common N X Y
  intro q Q
  rw [Nat.primeFactors_prime_pow ha.ne' P,mem_singleton] at Q
  exact Q.symm ▸ D

#print axioms Family.constant

end Torus.Projection.Box.Copies
