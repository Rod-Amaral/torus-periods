import TorusFiveArborSurplusCut
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime]
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι}
variable {c:ι→ℕ}  {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Surplus
variable {x y u v w:ι→ZMod p} {t₀ u₀:ZMod p} {S T U E:Event ι p} {F G B C:Finset (Event ι p)}

inductive Reduce {ι:Type} {p:ℕ} [Fact p.Prime] :
    Finset (Event ι p) → Finset (Event ι p) → Prop
  | done (F:Finset (Event ι p)) : Reduce F F
  | one {F G:Finset (Event ι p)} {v:ι→ZMod p} (L:(touched F v).card<p)
      (K:Reduce (F \ touched F v) G):Reduce F G
  | several {F B G:Finset (Event ι p)} (U:B⊆F) (W:Wide F) (L:(F \ B).card<p)
      (X:2<(exposed B).card) (K:Reduce B G):Reduce F G

theorem Reduce.sub (A:Reduce F G):G⊆F:=by
  induction A with
  | done => exact Subset.refl _
  | one _ _ ih => exact ih.trans sdiff_subset
  | several U _ _ _ _ ih => exact ih.trans U

theorem Reduce.keeps (P:2<p) (V:∀T∈F,Affine T) (H:Flow.Listed F)
    (A:Reduce F G) (D:C⊆F) (R:Core C):C⊆G:=by
  induction A with
  | done => exact D
  | one L _ ih =>
    exact ih (fun _ I=>V _ (mem_sdiff.mp I).1)
      (fun _ I=>H _ (mem_sdiff.mp I).1) (peel D R L)
  | several U W L X _ ih =>
    exact ih (fun _ I=>V _ (U I)) (fun _ I=>H _ (U I)) (cut P V H U W L X D R)

theorem Reduce.iff (P:2<p) (V:∀T∈F,Affine T) (H:Flow.Listed F)
    (A:Reduce F G):(∃x,Avoids F x) ↔ ∃x,Avoids G x:=by
  refine ⟨fun ⟨x,X⟩=>⟨x,fun _ I=>X _ (A.sub I)⟩,?_⟩
  rintro ⟨x,X⟩
  by_contra N
  obtain ⟨C,D,R⟩:=(core_iff V).mp N
  exact R.cover ⟨x,fun _ M=>X _ (A.keeps P V H D R M)⟩

theorem Reduce.geometric (P:2<p) (V:∀T∈F,Affine T) (H:Flow.Listed F)
    (A:Reduce F G) (D:Cheap G):(∃x,Avoids F x) ↔ ¬Blocked G:=
  (A.iff P V H).trans (sharp P (fun _ I=>V _ (A.sub I)) (fun _ I=>H _ (A.sub I)) D)

theorem Reduce.small (P:2<p) (V:∀T∈F,Affine T) (H:Flow.Listed F)
    (A:Reduce F G) (D:Cheap G):Bounded F:=by
  intro C U R
  exact D.bound P (fun _ I=>V _ (A.sub I)) (fun _ I=>H _ (A.sub I)) _ (A.keeps P V H U R) R

theorem easy_empty (p:ℕ) [Fact p.Prime] (ι:Type):Cheap (∅:Finset (Event ι p)):=by
  exact ⟨∅,Subset.refl _,fun _ I=>False.elim (notMem_empty _ I),by simp [(prime p).pos]⟩

end Surplus

end Repair

end Torus.Compression
