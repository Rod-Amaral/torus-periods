import TorusFiveArborUltraBad
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}


open Torus.Compression Torus.Compression.Pivot
variable {p r s t m d h j D:ℕ} {f:ι→κ→Point} {z:ι→Point} {σ:ι→κ}


def Meets (r s p t D:ℕ) (z:ι→Point) (c:ι→ℕ) (S:Finset ι) :=
  Selected p t (fun i:S=>z i) (fun i:S=>c i) ∧
  Cap (r*p^t) (s*p^(t+D)) (fun i:S=>z i) ∧
  Separated p t D (fun i:S=>z i)

variable [Fact p.Prime]

theorem project_set (co:(r*s).Coprime p)
    (H:Cap (r*p^m) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (tm:t≤m)
    (B:∀i∈S,c i≤D) (G:∀i∈S,Group p t m (c i) (f i))
    (C:Clique (Opp (Bad p t (fun i=>f i (σ i)) c)) S) :
    Meets r s p t D (fun i=>f i (σ i)) c S := by
  let f' := fun i:S=>f i
  have K:=bad_selected.mp C
  have V:=K.separated (fun i=>B i i.2)
  refine ⟨K,?_,V⟩
  have N:Network p t m D f' (fun i=>c i) (fun i=>σ i):=by
    refine ⟨fun i=>B i i.2,fun i=>G i i.2,V,?_,?_⟩
    · intro i j _ ij X
      exact False.elim (C _ i.2 _ j.2 (fun Z=>ij (Subtype.ext Z)) X)
    intro i j _ ij _ _ X
    exact False.elim (C _ i.2 _ j.2 (fun Z=>ij (Subtype.ext Z)) X)
  refine Network.project (n:=n) co ?_ ?_ N tm
  · have inj:Function.Injective (fun i:S×κ=>(i.1.val,i.2)):=by
      intro i j Q
      exact Prod.ext (Subtype.ext (congrArg Prod.fst Q)) (congrArg (fun u:ι×κ=>u.2) Q)
    intro i j l ij il jl
    exact H (i.1.val,i.2) (j.1.val,j.2) (l.1.val,l.2) (inj.ne ij) (inj.ne il) (inj.ne jl)
  intro i j l ij il jl
  exact I i j l (Subtype.val_injective.ne ij) (Subtype.val_injective.ne il)
    (Subtype.val_injective.ne jl)

def Plan (r s p t D:ℕ) (z:ι→Point) (c w:ι→ℕ) (E:Finset ι) (k:ℕ) :=
  ∃C:ℕ→Finset ι,(∀j<k,C j⊆E ∧ Meets r s p t D z c (C j)) ∧
    ∀i∈E, (∑j∈range k,if i∈C j then 1 else (0:ℕ))=w i

theorem plan_iff (co:(r*s).Coprime p)
    (H:Cap (r*p^m) (s*p^n) (Function.uncurry f))
    (I:Invariant r s f) (L:0<t) (tm:t≤m)
    (B:∀i∈E,c i≤D) (G:∀i∈E,Group p t m (c i) (f i)):
    Plan r s p t D (fun i=>f i (σ i)) c w E k ↔
    Bound (Bad p t (fun i=>f i (σ i)) c) E w k := by
  rw [←(bad_perfect L).iff]
  constructor
  · rintro ⟨C,V,F⟩
    exact ⟨C,fun i H=>⟨(V i H).1,bad_selected.mpr (V i H).2.1⟩,F⟩
  rintro ⟨C,V,F⟩
  refine ⟨C,?_,F⟩
  intro i J
  obtain ⟨U,W⟩:=V i J
  exact ⟨U,project_set co H I tm (fun l A=>B _ (U A)) (fun l A=>G _ (U A)) W⟩

end Threshold

end Torus.Decomposition
