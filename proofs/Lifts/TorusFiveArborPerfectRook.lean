import TorusFiveArborPerfectHall
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable [Fintype κ] [DecidableEq κ] {b:κ×κ→ℕ} {I J:Finset κ}


def Rook (p q:κ×κ):Prop := p.1=q.1 ∨ p.2=q.2

def across (i:κ) := univ.image fun j:κ=>(i,j)
def down (j:κ) := univ.image fun i:κ=>(i,j)

@[simp] theorem inAcross {i:κ} {z:κ×κ} : z∈across i ↔ z.1=i :=by
  cases z;simp [across,eq_comm]

@[simp] theorem inDown {j:κ} {z:κ×κ} : z∈down j ↔ z.2=j :=by
  cases z;simp [down,eq_comm]

theorem acrossSum (i:κ) : ∑z∈across i,b z=row b i:=by
  rw [across,sum_image]
  · rfl
  intro u _ v _ K
  exact congrArg Prod.snd K

theorem downSum (j:κ) : ∑z∈down j,b z=col b j:=by
  rw [down,sum_image]
  · rfl
  intro u _ v _ K
  exact congrArg Prod.fst K

theorem acrossClique (i:κ): Clique Rook (across i):=by
  intro x X y Y _
  exact Or.inl ((inAcross.mp X).trans (inAcross.mp Y).symm)

theorem downClique (j:κ): Clique Rook (down j):=by
  intro x X y Y _
  exact Or.inr ((inDown.mp X).trans (inDown.mp Y).symm)

theorem axis {W:Finset (κ×κ)} (C:Clique Rook W) (N:W.Nonempty):
    (∃i,W⊆across i) ∨ ∃j,W⊆down j := by
  obtain ⟨x,X⟩:=N
  have B (u) (U:u∈W) (v) (V:v∈W):Rook u v:=by
    by_cases D:u=v
    · exact Or.inl (congrArg Prod.fst D)
    exact C _ U _ V D
  by_cases L:∀u∈W,u.1=x.1
  · exact Or.inl ⟨_,fun _ U=>inAcross.mpr (L _ U)⟩
  push Not at L
  obtain ⟨y,Y,D⟩:=L
  have Z: y.2=x.2:=(B y Y x X).resolve_left D
  right
  refine ⟨x.2,?_⟩
  intro v V
  apply inDown.mpr
  rcases B v V x X with F|F
  · exact ((B v V y Y).resolve_left (fun H=>D (H.symm.trans F))).trans Z
  exact F

theorem mandatory (B:Bound R E w k) (U:T⊆E) (D:Clique R T) (L:S⊆T)
    (Y:∑i∈S,w i=k) (Z:u∈T) (W:0<w u) : u∈S := by
  by_contra M
  have R:=sum_le_sum_of_subset (f:=w) (insert_subset Z L)
  rw [sum_insert M,Y] at R
  have:=B T U D
  omega

end Torus.Decomposition
