import TorusFiveArborFlowPeriod
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {F:Finset (Event ι 2)} {u₁ v₁:ZMod 2} {x₁:ι→ZMod 2}

/-- An equation prescribes the difference along an edge. -/
def Edge (F:Finset (Event ι 2)) (i j:ι) (u:ZMod 2):Prop:=
  ∃S∈F,∀x:ι→ZMod 2,x∉S ↔ x j-x i=u

theorem bit {S:Event ι 2} (E:Equation S):
    ∃i j:ι,∃u:ZMod 2,i≠j ∧ ∀x:ι→ZMod 2,x∉S ↔ x j-x i=u:=by
  obtain ⟨i,j,l,m,c,I,J,rfl⟩:=E
  have B:∀x c:ZMod 2,x≠c ↔ x=c+1:=by decide
  rcases (by decide:∀x:ZMod 2,x=0 ∨ x=1) m with rfl|rfl
  · exact ⟨i,l,c+1,I,fun x=>by simpa using B (x l-x i) c⟩
  exact ⟨j,l,c+1,J,fun x=>by simpa using B (x l-x j) c⟩

theorem edges (H:Flow.Listed F):
    Avoids F x₁ ↔ Set.univ∉F ∧ ∀i j u,Edge F i j u → x₁ j-x₁ i=u:=by
  constructor
  · intro V
    refine ⟨fun T=>V _ T (Set.mem_univ _),?_⟩
    rintro i j u ⟨S,T,Q⟩
    exact (Q _).mp (V _ T)
  rintro ⟨K,V⟩ S T
  rcases H _ T with rfl|E
  · exact False.elim (K T)
  obtain ⟨i,j,u,_,Q⟩:=bit E
  exact (Q _).mpr (V _ _ _ ⟨_,T,Q⟩)

inductive Walk (F:Finset (Event ι 2)):ι→ι→ZMod 2→Prop
| stay (i:ι):Walk F i i 0
| link {i j:ι} {u:ZMod 2}:Edge F i j u → Walk F i j u
| back {i j:ι} {u:ZMod 2}:Walk F i j u → Walk F j i (-u)
| join {i j l:ι} {u v:ZMod 2}:Walk F i j u → Walk F j l v → Walk F i l (u+v)

theorem Walk.sum (V:∀i j u,Edge F i j u → x₁ j-x₁ i=u)
    (W:Walk F i j u₁):x₁ j-x₁ i=u₁:=by
  induction W with
  | stay =>simp
  | link E =>exact V _ _ _ E
  | back W ih =>rw [←ih,neg_sub]
  | join J K a b =>rw [←a,←b];ring

#print axioms bit
#print axioms Walk.sum

end Switch

end Repair

end Torus.Compression
