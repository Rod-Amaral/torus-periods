import TorusFiveArborPerfectGrid
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable [DecidableEq κ] {f:ι→κ} {B:κ→κ→Prop} {V:Finset κ}


def part (E:Finset ι) (f:ι→κ) (j:κ) := E.filter fun i=>f i=j

def Between (R:ι→ι→Prop) (E:Finset ι) (f:ι→κ) (B:κ→κ→Prop) :=
  ∀u∈E,∀v∈E,f u≠f v → (R u v ↔ B (f u) (f v))

def Maxima (w:ι→ℕ) (R:ι→ι→Prop) (E:Finset ι) (f:ι→κ) (M:κ→Finset ι) (b:κ→ℕ) :=
  ∀j,M j⊆part E f j ∧ Clique R (M j) ∧ (∑i∈M j,w i)=b j ∧ Bound R (part E f j) w (b j)

theorem maxima (w:ι→ℕ) (R:ι→ι→Prop) (E:Finset ι) (f:ι→κ) :
    ∃M b, Maxima w R E f M b := by
  have H (j:κ):∃T⊆part E f j,Clique R T ∧ Bound R (part E f j) w (∑i∈T,w i):=by
    let W:=(part E f j).powerset.filter (Clique R)
    obtain ⟨T,K,C⟩:=exists_max_image W (fun T=>∑i∈T,w i)
      ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),Clique.empty R⟩⟩
    obtain ⟨G,L⟩:=mem_filter.mp K
    exact ⟨_,mem_powerset.mp G,L,fun S Y D=>C S (mem_filter.mpr ⟨mem_powerset.mpr Y,D⟩)⟩
  choose M X C K using H
  exact ⟨M,fun j=>∑i∈M j,w i,fun j=>⟨X j,C j,rfl,K j⟩⟩

variable {M:κ→Finset ι} {b:κ→ℕ}

theorem Maxima.outer (F:Maxima w R E f M b) (D:Between R E f B)
    (Q:Bound R E w k) : Bound B V b k := by
  intro W _ C
  let T:=E.filter fun i=>f i∈W ∧ i∈M (f i)
  have L:T⊆E:=filter_subset _ _
  have P:Clique R T:=by
    intro x X y Y N
    obtain ⟨U,J,P⟩:=mem_filter.mp X
    obtain ⟨Z,K,R⟩:=mem_filter.mp Y
    by_cases H:f x=f y
    · rw [H] at P
      exact (F _).2.1 _ P _ R N
    exact (D _ U _ Z H).mpr (C _ J _ K H)
  have maps:∀i∈T,f i∈W:=fun _ I=>(mem_filter.mp I).2.1
  have G:=Q T L P
  rw [←sum_fiberwise_of_maps_to maps w] at G
  convert G using 1
  apply sum_congr rfl
  intro j J
  have A:T.filter (fun i=>f i=j)=M j:=by
    ext x
    constructor
    · intro X
      obtain ⟨U,Y⟩:=mem_filter.mp X
      exact Y ▸ (mem_filter.mp U).2.2
    intro X
    obtain ⟨Z,K⟩:=mem_filter.mp ((F j).1 X)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Z,by rw [K];exact ⟨J,X⟩⟩,K⟩
  rw [A,(F j).2.2.1]

end Torus.Decomposition
