import TorusBase
import Mathlib.Combinatorics.Hall.Finite
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}


def Opp (R:ι→ι→Prop) (u v:ι) := ¬ R u v

def Clique (R:ι→ι→Prop) (S:Finset ι):Prop :=
  ∀u∈S,∀v∈S,u≠v → R u v

def Bound (R:ι→ι→Prop) (E:Finset ι) (w:ι→ℕ) (k:ℕ):Prop :=
  ∀S⊆E,Clique R S → ∑i∈S,w i ≤ k

def Perfect (R:ι→ι→Prop) (E:Finset ι):Prop :=
  ∀w:ι→ℕ,∀k:ℕ,0<k → Bound R E w k →
    ∃T⊆E,Clique (Opp R) T ∧ ∀S⊆E,Clique R S → ∑i∈S,w i=k →
      ∃i∈S,i∈T ∧ 0<w i

theorem Clique.sub (C:Clique R S) (L:T⊆S) : Clique R T :=
  fun _ X _ Y=>C _ (L X) _ (L Y)

theorem Clique.empty (R:ι→ι→Prop) : Clique R ∅ := by simp [Clique]

theorem Clique.one (R:ι→ι→Prop) (i:ι) : Clique R {i} := by simp [Clique]

theorem Bound.vertex (B:Bound R E w k) (U:u∈E) : w u≤k := by
  simpa using B {u} (singleton_subset_iff.mpr U) (Clique.one R u)

theorem coincide (C:Clique R S) (I:Clique (Opp R) T) (X:u∈S) (Y:v∈S)
    (U:u∈T) (V:v∈T) : u=v := by
  by_contra D
  exact I _ U _ V D (C _ X _ Y D)

noncomputable def drop (w:ι→ℕ) (T:Finset ι) (i:ι) := if i∈T then w i-1 else w i

theorem drop_le (w:ι→ℕ) (T:Finset ι) (i:ι) : drop w T i ≤ w i := by
  unfold drop;split <;>omega

theorem decrement (B:Bound R E w (k+1))
    (W:∀S⊆E,Clique R S → ∑i∈S,w i=k+1 → ∃i∈S,i∈T ∧ 0<w i) :
    Bound R E (drop w T) k := by
  intro S L C
  have P:=B S L C
  have V (i) (_:i∈S):drop w T i≤w i:=drop_le _ _ _
  by_cases D:∑i∈S,w i=k+1
  · obtain ⟨i,X,Y,Z⟩:=W S L C D
    have H:drop w T i<w i:=by rw [drop,ite_eq_left Y];omega
    exact Nat.le_of_lt_succ ((sum_lt_sum V ⟨i,X,H⟩).trans_eq D)
  exact (sum_le_sum V).trans (by omega)

end Torus.Decomposition
