import TorusFiveArborPerfectRule
import Mathlib.Data.Fintype.Option
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable {α:Type} {D:Finset α} {L:α→κ→κ} {X:ι→κ}

variable {p m j:ℕ} [Fact p.Prime] {f:ι→Point}
variable {Y:ℕ→ι→Finset (Dir p)} {x y:Plane p}


def Local (p m:ℕ) (f:ι→Point) (E:Finset ι) (Y:ℕ→ι→Finset (Dir p)) :=
  ∀j<m,∀u∈E,∀v∈E,same p f j u v → Y j u=Y j v

def Allowed (p:ℕ) [Fact p.Prime] (D:Finset (Dir p)) := D.card≤2 ∨ (univ \ D).card≤2

theorem Local.rules (K:Local p m f E Y) (A:∀j<m,∀i∈E, Allowed p (Y j i)):
    Rules p m f E (links p m f Y) := by
  intro j J S L C
  by_cases Z:S.Nonempty
  · obtain ⟨i,I⟩:=Z
    have H (u) (U:u∈S) (v) (V:v∈S) (N:digit p f j u≠digit p f j v):
        links p m f Y u v ↔ Shares (axisMap p) (Y j i) (digit p f j u) (digit p f j v):=by
      rw [atDigit J (C u U v V) N,K _ J _ (L U) _ (L I) (C _ U _ I)]
    rcases A _ J _ (L I) with B|B
    · exact ⟨_,B,Or.inl H⟩
    exact ⟨_,B,Or.inr fun _ U _ V N=>(H _ U _ V N).trans (flip_axis _ N)⟩
  exact ⟨∅,by simp,Or.inl (fun _ I=>False.elim (Z ⟨_,I⟩))⟩

theorem Local.perfect (K:Local p m f E Y) (A:∀j<m,∀i∈E, Allowed p (Y j i)):
    Perfect (links p m f Y) E := by
  apply (K.rules A).finish
  rintro u _ v _ T _ ⟨j,J,H,N,_⟩
  exact N (H.step.mpr (T.lower J))

theorem smallPrime (P:p≤3) (D:Finset (Dir p)) : Allowed p D:=by
  rw [Allowed,card_sdiff_of_subset (subset_univ _),card_univ]
  unfold Dir
  rw [Fintype.card_option,ZMod.card]
  omega

theorem all_choices (P:p≤3) (K:Local p m f E Y):
    Layers (links p m f Y) E w k ↔ Bound (links p m f Y) E w k :=
  (K.perfect fun _ _ _ _=>smallPrime P _).iff

theorem fixed {D:Finset (Dir p)} (P:Allowed p D) (f:ι→Point) (m:ℕ) (E:Finset ι) :
    Perfect (links p m f (fun _ _=>D)) E := by
  have K:Local p m f E (fun _ _=>D):=fun _ _ _ _ _ _ _=>rfl
  exact K.perfect fun _ _ _ _=>P

end Torus.Decomposition
