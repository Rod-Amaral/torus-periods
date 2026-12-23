import TorusFiveArborPerfectLayers
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable {α:Type} {D:Finset α} {L:α→κ→κ} {X:ι→κ}


def Unique (L:α→κ→κ) := ∀a b:α,a≠b → ∀x y:κ,L a x=L a y → L b x=L b y → x=y

def Shares (L:α→κ→κ) (D:Finset α) (x y:κ) := ∃a∈D,L a x=L a y

theorem Unique.encode (H:Unique L) (U:D.card≤2) :
    ∃f:κ→κ×κ,Function.Injective f ∧
      ∀x y:κ,x≠y → (Rook (f x) (f y) ↔ Shares L D x y) :=by
  rcases Nat.eq_zero_or_pos D.card with Z|Z
  · rw [card_eq_zero.mp Z]
    exact ⟨fun i=>(i,i),fun _ _ K=>congrArg Prod.fst K,fun _ _ N=>by simp [Shares,Rook,N]⟩
  by_cases W:D.card=1
  · obtain ⟨a,rfl⟩:=card_eq_one.mp W
    exact ⟨fun i=>(L a i,i),fun _ _ K=>congrArg Prod.snd K,fun _ _ N=>by simp [Shares,Rook,N]⟩
  obtain ⟨a,b,B,rfl⟩:=card_eq_two.mp (show D.card=2 by omega)
  refine ⟨fun i=>(L a i,L b i),fun _ _ K=>H _ _ B _ _ (congrArg Prod.fst K)
    (congrArg Prod.snd K),?_⟩
  intro x y _
  simp [Shares,Rook]

def SmallRule (L:α→κ→κ) (X:ι→κ) (E:Finset ι) (R:ι→ι→Prop) :=
  ∃D:Finset α,D.card≤2 ∧
    ((∀u∈E,∀v∈E,X u≠X v → (R u v ↔ Shares L D (X u) (X v))) ∨
     (∀u∈E,∀v∈E,X u≠X v → (R u v ↔ ¬Shares L D (X u) (X v))))

theorem SmallRule.join [Fintype κ] [DecidableEq κ] (A:SmallRule L X E R) (H:Unique L)
    (P:∀S⊆E,(∀u∈S,∀v∈S,X u=X v) → Perfect R S) : Perfect R E := by
  obtain ⟨D,C,Z⟩:=A
  obtain ⟨f,I,Y⟩:=H.encode C
  have K (a):Perfect R (part E (f ∘ X) a):=by
    apply P _ (filter_subset _ _)
    intro u U v V
    exact I ((mem_filter.mp U).2.trans (mem_filter.mp V).2.symm)
  rcases Z with B|B
  · apply combine _ (rook κ) K
    intro u U v V N
    have M:X u≠X v:=fun Q=>N (congrArg f Q)
    exact (B u U v V M).trans (Y _ _ M).symm
  apply combine _ (rookComplement κ) K
  intro u U v V N
  have M:X u≠X v:=fun Q=>N (congrArg f Q)
  exact (B u U v V M).trans (not_congr (Y _ _ M).symm)

end Torus.Decomposition
