import TorusFiveArborRepairVector
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

variable {x y v₀:ι→ZMod p} {t₀ u₀:ZMod p} {S:Event ι p} {F G:Finset (Event ι p)}

noncomputable def touched (F:Finset (Event ι p)) (v:ι→ZMod p):Finset (Event ι p):=
  F.filter (fun S=>Affects S v)

def Peels (F:Finset (Event ι p)):Prop:=
  ∀G⊆F,G.Nonempty → ∃v,(touched G v).Nonempty ∧ (touched G v).card<p

theorem restore (H:∀S∈F,Affine S) (U:(touched F v₀).card<p)
    (Q:Avoids (F \ touched F v₀) x):
    ∃t,Avoids F (move x v₀ t):=by
  obtain ⟨t,T⟩:=scalar (F:=touched F v₀) (fun _ B=>H _ (mem_filter.mp B).1)
    (fun _ B=>(mem_filter.mp B).2) U x
  refine ⟨t,?_⟩
  intro S B
  by_cases K:Affects S v₀
  · exact T _ (mem_filter.mpr ⟨B,K⟩)
  exact still K (Q _ (mem_sdiff.mpr ⟨B,fun E=>K (mem_filter.mp E).2⟩)) _

theorem solve (H:∀S∈F,Affine S) (P:Peels F):∃x,Avoids F x:=by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases U:F.Nonempty
    · obtain ⟨v,B,C⟩:=P F (Subset.refl _) U
      obtain ⟨S,E⟩:=B
      have K:F \ touched F v ⊂ F:=by
        refine ⟨sdiff_subset,fun N=>?_⟩
        exact (mem_sdiff.mp (N (mem_filter.mp E).1)).2 E
      obtain ⟨x,X⟩:=ih _ K (fun _ A=>H _ (K.1 A)) (fun _ A=>P _ (A.trans K.1))
      obtain ⟨t,T⟩:=restore H C X
      exact ⟨_,T⟩
    exact ⟨fun _=>0,fun S B=>False.elim (U ⟨S,B⟩)⟩

theorem obstruction (H:∀S∈F,Affine S) (N:¬∃x,Avoids F x):
    ∃G⊆F,G.Nonempty ∧ ∀v,(touched G v).Nonempty → p≤(touched G v).card:=by
  have K:¬Peels F:=fun V=>N (solve H V)
  unfold Peels at K
  push Not at K
  exact K

#print axioms restore
#print axioms solve
#print axioms obstruction

end Repair

end Torus.Compression
