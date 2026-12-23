import TorusFiveArborPackStrip
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

theorem tagsOne :
    (∃H,Labels p a 0 S cols H) ↔ need p a S cols≤1:=by
  constructor
  · rintro ⟨H,G⟩
    apply packed_iff.mp
    refine ⟨fun _=>0,H,?_,fun i hi j hj N _=>G _ hi _ hj N⟩
    exact card_le_one.mpr (by simp)
  intro Q
  obtain ⟨F,H,I,G⟩:=packed_iff.mpr Q
  exact ⟨H,fun i hi j hj N=>G _ hi _ hj N
    (card_le_one.mp I _ (mem_image_of_mem F hi) _ (mem_image_of_mem F hj))⟩

def Aligned (p D t a:ℕ) (S:Finset ι) (cols heights:ι→ℤ):Prop:=
  ∀i∈S,∀j∈S,i≠j →
    (heights i≡heights j [ZMOD (p:ℤ)^(D+t)] → cols i≡cols j [ZMOD (p:ℤ)^t]) ∧
    (¬heights i≡heights j [ZMOD (p:ℤ)^(D+t)] →
      Gap p (t+a) D (cols i,heights i) (cols j,heights j))

def Remaining (p D t a:ℕ) [Fact p.Prime] (S:Finset ι) (cols heights:ι→ℤ):Prop:=
  ∀v:ZMod (p^(D+t)), need p a (child (p^(D+t)) S heights v) (tail (p^t) cols)≤1

omit [Fact p.Prime] in
theorem digit_iff (p b:ℕ) (X:ι→ℤ) (i j:ι):
    Branch.digit (p^b) X i=Branch.digit (p^b) X j ↔ X i≡X j [ZMOD (p:ℤ)^b]:=by
  rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff]
  rfl

theorem stripCols (E:cols i≡cols j [ZMOD (p:ℤ)^t]) (R:ℤ):
    Gap p (t+a) D (cols i,R+(p:ℤ)^(D+t)*Y) (cols j,R+(p:ℤ)^(D+t)*V) ↔
      Gap p a 0 (tail (p^t) cols i,Y) (tail (p^t) cols j,V):=by
  rw [restore_pow p t cols i,restore_pow p t cols j,(digit_iff ..).mpr E]
  exact strip _ _

#print axioms tagsOne
#print axioms stripCols

end Packing

end Torus.Compression
