import TorusFiveArborOrbitRayForestChoice
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {s:Time α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)}

def split (G:Route α h) (n:ℕ) (x:α) (I:Finset (Fin h)):Prop:=
  (∀i∈I,x∉branch G n (G.go i x) (skip i)) ∧ ∀i∈I,∀j∈I,i≠j →
    Disjoint (branch G n (G.go i x) (skip i)) (branch G n (G.go j x) (skip j))

def tree (G:Route α h):ℕ → α → Finset (Fin h) → Prop
 | 0,_,_=>True
 | n+1,x,I=>split G n x I ∧ ∀i∈I,tree G n (G.go i x) (skip i)

theorem shorter (V:tree G (n+1) x I):tree G n x I:=by
  induction n generalizing x I with
  | zero=>trivial
  | succ n ih=>
    rw [tree] at V ⊢
    obtain ⟨⟨U,B⟩,W⟩:=V
    refine ⟨⟨?_,?_⟩,fun i H=>ih (W i H)⟩
    · exact fun i M E=>U i M (branch_mono _ _ _ _ E)
    intro i M j L E
    exact Disjoint.mono (branch_mono _ _ _ _) (branch_mono _ _ _ _) (B i M j L E)

theorem hit_reads (G:Route α h) (n:ℕ) (x:α) (i:Fin h):
    Reads (fun s=>¬hit G s n x i) (branch G n (G.go i x) (skip i)):=by
  apply Reads.negate
  intro f g E
  exact or_congr (reads _ _ _ _ f g E) (by rw [E _ (home G _ _ _)])

theorem split.root (S:split G n x I):
    Disjoint ({x}:Set α) {v|∃i∈I,v∈branch G n (G.go i x) (skip i)}:=by
  apply Set.disjoint_left.mpr
  rintro _ rfl ⟨i,H,V⟩
  exact S.1 i H V

def chanceAt (h:ℕ):ℕ → ℚ
 | 0=>0
 | n+1=>chanceAt h n+1/(h:ℚ)*(1-(chanceAt h n+1/(h:ℚ)))^(h-1)

end
end Torus.Duplex.Forest
