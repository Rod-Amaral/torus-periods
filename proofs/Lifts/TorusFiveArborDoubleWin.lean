import TorusFiveArborDoubleJoin
namespace Torus.Projection.Box.TwoAxes
open Finset Torus.Shear Rigid
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {A B C:Axis ι} {u u₁:A.Play} {v v₁:B.Play} {x y:ℤ}

theorem flat (D:A.depth=0) (S:Finset ι):Stable A B S:=by
  intro u w v
  congr 1
  ext
  simp only [mem,Axis.every D]

theorem flat_right (D:A.depth=0) (P:Positive A B S):∃y,Good B A (piece B S y):=by
  obtain ⟨y,T⟩:=must_hit P.flip (A.fixed 0)
  have V:Stable A B (piece B S y):=flat D _
  refine ⟨y,?_,Or.inr V⟩
  apply Positive.flip
  intro u v
  rw [←card_pos,V u (A.fixed 0) v,TwoAxes.flip]
  exact card_pos.mpr (T _)

def Step (A B:Axis ι) (S:Finset ι):Prop:=0<A.depth ∧ ∃x,Good A B (piece A S x)

theorem split_step (D:0<A.depth+B.depth) (P:Positive A B S) (H:Stable A B S):
    Step A B S ∨ Step B A S:=by
  by_cases Z:A.depth=0
  · exact Or.inr ⟨by omega,flat_right Z P⟩
  by_cases E:B.depth=0
  · exact Or.inl ⟨by omega,flat_right E P.flip⟩
  by_cases L:∃x,Positive A B (piece A S x)
  · obtain ⟨x,T⟩:=L
    exact Or.inl ⟨by omega,x,T,Or.inl (H.slice x)⟩
  exact Or.inr ⟨by omega,right P H (not_exists.mp L)⟩

theorem Good.step (D:0<A.depth+B.depth) (H:Good A B S):Step A B S ∨ Step B A S:=by
  rcases H.2 with J|J
  · exact split_step D H.1 J
  exact (split_step (by omega) H.1.flip J).symm

theorem win_zero (Z:A.depth+B.depth=0) (P:Positive A B S):Wins A B S:=by
  obtain ⟨i,I⟩:=P (A.fixed 0) (B.fixed 0)
  refine ⟨{i},singleton_subset_iff.mpr (mem.mp I).1,fun u v=>?_⟩
  simp [both,Axis.every (show A.depth=0 by omega),Axis.every (show B.depth=0 by omega)]

theorem solve (n:ℕ) (A B:Axis ι) (D:A.depth+B.depth≤n) (S:Finset ι) (H:Good A B S):
    Wins A B S:=by
  induction n generalizing A B S with
  | zero=>exact win_zero (by omega) H.1
  | succ n ih=>
    by_cases Z:A.depth+B.depth=0
    · exact win_zero Z H.1
    rcases H.step (by omega) with ⟨L,x,T⟩|⟨L,y,T⟩
    · exact join T L (ih _ _ (by simp only [Axis.next];omega))
    exact (join T L (ih _ _ (by simp only [Axis.next];omega))).flip

theorem Good.win (H:Good A B S):Wins A B S:=solve _ _ _ le_rfl _ H

#print axioms Good.win

end Torus.Projection.Box.TwoAxes
