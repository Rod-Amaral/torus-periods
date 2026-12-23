import TorusFiveArborUltraGrouping
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}


open Torus.Compression Torus.Compression.Pivot
variable {p r s t m d h j D:ℕ} {f:ι→κ→Point} {z:ι→Point} {σ:ι→κ}


theorem triangle_free (B:∀T⊆S,Clique (Bad p t z c) T → T.card≤2):
    NoTriangle p t (fun i:S=>z i) (fun i:S=>c i) := by
  intro i j l ij il jl A C F
  have I:i.val≠j.val:=Subtype.val_injective.ne ij
  have J:i.val≠l.val:=Subtype.val_injective.ne il
  have K:j.val≠l.val:=Subtype.val_injective.ne jl
  have M:Clique (Bad p t z c) {i.val,j.val,l.val}:=by
    intro x X y Y N
    simp only [mem_insert,mem_singleton] at X Y
    rcases X with rfl|rfl|rfl <;>rcases Y with rfl|rfl|rfl
    · exact False.elim (N rfl)
    · exact A
    · exact F.symm
    · exact A.symm
    · exact False.elim (N rfl)
    · exact C
    · exact F
    · exact C.symm
    · exact False.elim (N rfl)
  have D:=B _ (insert_subset i.2 (insert_subset j.2 (singleton_subset_iff.mpr l.2))) M
  simp [I,J,K] at D

def Loose (p t D:ℕ) (z:ι→Point) (c:ι→ℕ) (E:Finset ι) :=
  (∀i∈E,∀j∈E,i≠j → Gap p t D (z i) (z j)) ∧
  ∀i∈E,∀j∈E,∀l∈E,i≠j → Bad p t z c i j → AllowedEdge p t (z i) (z j) (z l)

theorem Loose.across (L:0<t) (H:Separated p t D z) (U:Across p t z c) : Loose p t D z c E :=
  ⟨fun _ _ _ _ N=>H _ _ N,fun _ _ _ _ _ _ N V=>.inr (wide_of_unit L (U _ _ N V))⟩

variable [Fact p.Prime]

def DoublePlan (r s p t D:ℕ) (z:ι→Point) (c:ι→ℕ) (E:Finset ι) (k:ℕ) :=
  ∃g,Grouping (Bad p t z c) E k 2 g ∧
    ∀j<k, Cap (r*p^t) (s*p^(t+D)) (fun i:cell E g j=>z i) ∧
      Separated p t D (fun i:cell E g j=>z i)

theorem double_iff (co:(r*s).Coprime p)
    (H:Cap (r*p^m) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (L:0<t) (tm:t≤m)
    (B:∀i∈E,c i≤D) (G:∀i∈E,Group p t m (c i) (f i))
    (U:Loose p t D (fun i=>f i (σ i)) c E):
    DoublePlan r s p t D (fun i=>f i (σ i)) c E k ↔
      ∀T⊆E,Clique (Bad p t (fun i=>f i (σ i)) c) T → T.card≤k*2 := by
  rw [←(bad_perfect L).grouping (by decide : 0<2)]
  constructor
  · rintro ⟨g,V,_⟩
    exact ⟨g,V⟩
  rintro ⟨g,V⟩
  refine ⟨g,V,?_⟩
  intro j J
  let S:=cell E g j
  have W:S⊆E:=cell_sub _ _ _
  have K (i:S):i.val∈E:=W i.2
  have R:Network p t m D (fun i:S=>f i) (fun i=>c i) (fun i=>σ i):=by
    exact ⟨fun i=>B _ (K i),fun i=>G _ (K i),
      fun i l N=>U.1 _ (K i) _ (K l) (Subtype.val_injective.ne N),
      fun i l h N=>U.2 _ (K i) _ (K l) _ (K h) (Subtype.val_injective.ne N),
      triangle_free (V.2 j J)⟩
  refine ⟨Network.project (n:=n) co ?_ ?_ R tm,R.sep⟩
  · have inj:Function.Injective (fun i:S×κ=>(i.1.val,i.2)):=by
      intro i l Q
      exact Prod.ext (Subtype.ext (congrArg Prod.fst Q)) (congrArg (fun u:ι×κ=>u.2) Q)
    intro i h l ih il hl
    exact H (i.1.val,i.2) (h.1.val,h.2) (l.1.val,l.2) (inj.ne ih) (inj.ne il) (inj.ne hl)
  intro i h l ih il hl
  exact I i h l (Subtype.val_injective.ne ih) (Subtype.val_injective.ne il)
    (Subtype.val_injective.ne hl)

end Threshold

end Torus.Decomposition
