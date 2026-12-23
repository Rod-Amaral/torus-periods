import TorusFiveEnvCode
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

structure Admits (M:Map') (C:K→ℕ) : Prop where
  bounded:∀r,C r≤3
  three:∀i j,M i j≤3
  cost:∀i j,0<M i j→∀r,beam M i j r≤C r
  twin:∀i j,2≤M i j→∃r,beam M i j r=0 ∧ C r=3
  triple:∀i j,M i j=3→∀r,beam M i j r=0 ∧ C r=3

theorem digits : ∀u:K,u=0 ∨ u=1 ∨ u=2:=by decide +kernel

theorem Admits.test (G:Admits M C) : legal M (C 0) (C 1) (C 2):=by
  intro i j
  unfold allows
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  by_cases e:M i j=0
  · exact Or.inl e
  have P:=G.cost i j (by omega)
  right
  refine ⟨⟨⟨P 0,P 1⟩,P 2⟩,?_⟩
  have U:=G.three i j
  by_cases one:M i j=1
  · exact Or.inl (Or.inl one)
  by_cases two:M i j=2
  · obtain ⟨r,h⟩:=G.twin i j two.ge
    left;right
    refine ⟨two,?_⟩
    rcases digits r with rfl|rfl|rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have E:M i j=3:=by omega
  have A:=G.triple i j E 0
  have B:=G.triple i j E 1
  have D:=G.triple i j E 2
  right;exact ⟨⟨E,by omega⟩,by omega⟩

def turn (M:Map') (s t:K) : Map' := fun i j=>M i (j+(s+i*t))
def rotate (C:K→ℕ) (t:K) := fun r=>C (r+t)

theorem rotated (M:Map') (i j r s t:K):
    beam (turn M s t) i j r=beam M i (j+(s+i*t)) (r+t):=by
  unfold beam turn
  rw [show j+r+(s+(i+1)*t)=j+(s+i*t)+(r+t) by ring,
      show j-r+(s+(i-1)*t)=j+(s+i*t)-(r+t) by ring]

theorem Admits.turn (G:Admits M C) (s t:K) : Admits (turn M s t) (rotate C t):=by
  refine ⟨fun _=>G.bounded _,fun _ _=>G.three _ _,?_,?_,?_⟩
  · intro i j h r
    rw [rotated];exact G.cost _ _ h _
  · intro i j h
    obtain ⟨u,Q⟩:=G.twin _ _ h
    exact ⟨u-t,by rw [rotated,rotate,sub_add_cancel];exact Q⟩
  · intro i j h r
    rw [rotated];exact G.triple _ _ h _

theorem transform (M:Map') (a b c:Letter) (u v w:K)
    (A:∀i,M 0 i=form a (i-u)) (B:∀i,M 1 i=form b (i-v))
    (D:∀i,M 2 i=form c (i-w)) :
    turn M u (v-u)=grid a b c (w-(u+2*(v-u))):=by
  funext i j
  unfold turn grid
  rcases digits i with rfl|rfl|rfl
  · simp [A]
  · simp [B]
  · rw [D,ite_eq_right (by decide:(2:K)≠0),ite_eq_right (by decide:(2:K)≠1)]
    congr 1;ring

#print axioms transform

end Torus.Pencil.Fuse.Envelope
