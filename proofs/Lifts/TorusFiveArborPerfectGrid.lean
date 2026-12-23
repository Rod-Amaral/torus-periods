import TorusFiveArborPerfectRook
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable [Fintype κ] [DecidableEq κ] {b:κ×κ→ℕ} {I J:Finset κ}


theorem rook (κ:Type) [Fintype κ] [DecidableEq κ] : Perfect (@Rook κ) univ := by
  intro b k N B
  have H (i:κ) : row b i≤k:=by
    rw [←acrossSum]
    exact B _ (subset_univ _) (acrossClique i)
  have L (j:κ) : col b j≤k:=by
    rw [←downSum]
    exact B _ (subset_univ _) (downClique j)
  obtain ⟨σ,M,Q⟩:=denseMatch N H L
  let T:=univ.image fun i=>(i,σ i)
  have U (i:κ):(i,σ i)∈T:=mem_image_of_mem _ (mem_univ i)
  refine ⟨T,subset_univ _,?_,?_⟩
  · intro x X y Y D R
    obtain ⟨i,_,rfl⟩:=mem_image.mp X
    obtain ⟨j,_,rfl⟩:=mem_image.mp Y
    have V:i=j:=R.elim id fun E=>M.injective E
    exact D (by rw [V])
  intro W _ C A
  have P:W.Nonempty:=by
    by_contra Z
    rw [not_nonempty_iff_eq_empty.mp Z,sum_empty] at A
    omega
  rcases axis C P with ⟨i,I⟩|⟨j,J⟩
  · have V:k≤row b i:=by rw [←acrossSum,←A];exact sum_le_sum_of_subset I
    have W:=(Q i).resolve_right (fun T=>T.1.not_ge V)
    exact ⟨_,mandatory B (subset_univ _) (acrossClique i) I A (inAcross.mpr rfl) W,U i,W⟩
  obtain ⟨i,rfl⟩:=M.surjective j
  have V:k≤col b (σ i):=by rw [←downSum,←A];exact sum_le_sum_of_subset J
  have W:=(Q i).resolve_right (fun T=>T.2.not_ge V)
  exact ⟨_,mandatory B (subset_univ _) (downClique (σ i)) J A (inDown.mpr rfl) W,U i,W⟩

theorem rookComplement (κ:Type) [Fintype κ] [DecidableEq κ] :
    Perfect (Opp (@Rook κ)) univ := (rook κ).opposite

end Torus.Decomposition
