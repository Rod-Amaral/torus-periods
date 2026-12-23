import TorusFiveArborDoubleExceptions
namespace Torus.Projection.Box.Cycle
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

open Pencil

theorem marked {X:ι→ℕ} (H:AffineTest m 2 f V) (J:Columnar m f V X)
    {a b:ℕ} (B:∀i∈V,X i=a ∨ X i=b):
    AffineTest m 1 f (V.filter (fun i=>X i=a)):=by
  intro t c
  let D:=pick m (fun y=>t*y+c) f V
  have E:D.card=2:=H t c
  have N:(D.filter (fun i=>X i=a)).card≤1:=by
    apply card_le_one.mpr
    intro i I j L
    exact J t c (mem_filter.mp I).1 (mem_filter.mp L).1
      ((mem_filter.mp I).2.trans (mem_filter.mp L).2.symm)
  have R:(D.filter (fun i=>¬X i=a)).card≤1:=by
    apply card_le_one.mpr
    have Z {i:ι} (T:i∈D.filter (fun i=>¬X i=a)):X i=b:=
      (B _ (mem_filter.mp (mem_filter.mp T).1).1).resolve_left (mem_filter.mp T).2
    intro i I j L
    exact J t c (mem_filter.mp I).1 (mem_filter.mp L).1 ((Z I).trans (Z L).symm)
  have F:=card_filter_add_card_filter_not (s:=D) (fun i=>X i=a)
  have U:pick m (fun y=>t*y+c) f (V.filter (fun i=>X i=a))=D.filter (fun i=>X i=a):=by
    ext i
    simp only [D,pick,mem_filter]
    tauto
  rw [U]
  omega

variable [Fintype ι]

theorem two_marks (N:0<m) (A:0<n) (P:p∈m.primeFactors)
    (D:n.factorization p=heightIndex p (m.factorization p))
    (H:Cap m n f) (J:Fintype.card ι=2*m) {a b:ℕ} (B:∀i,label f p i=a ∨ label f p i=b):
    Sheet m f (univ.filter (fun i=>label f p i=a)) ∧
      Sheet m f (univ \ univ.filter (fun i=>label f p i=a)):=by
  have Q:=Nat.prime_of_mem_primeFactors P
  have M:OtherMin m n p:=by
    intro q F
    rw [Q.primeFactors,mem_singleton] at F
    subst q
    exact ⟨P,D⟩
  have T:=two_test N H J
  have E:=marked T (partial_of N A M H J p Q.mem_primeFactors_self) (fun i _=>B i)
  exact ⟨(all_choices N).mp E,(all_choices N).mp (peel (k:=1) T (filter_subset _ _) E)⟩

theorem binary (N:0<m) (A:0<n) (P:2∣m)
    (D:n.factorization 2=heightIndex 2 (m.factorization 2))
    (H:Cap m n f) (J:Fintype.card ι=2*m):
    Sheet m f (univ.filter (fun i=>label f 2 i=0)) ∧
      Sheet m f (univ \ univ.filter (fun i=>label f 2 i=0)):=by
  apply two_marks (b:=1) N A (Nat.prime_two.mem_primeFactors P N.ne') D H J
  intro i
  have E:label f 2 i<2:=ZMod.val_lt _
  omega

#print axioms two_marks
#print axioms binary

end Torus.Projection.Box.Cycle
