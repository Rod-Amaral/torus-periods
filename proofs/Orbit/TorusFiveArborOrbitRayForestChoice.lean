import TorusFiveArborOrbitRayForestWalk
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {s:Time α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)}

theorem late (H:(s x).val<(s (G.go i x)).val):¬hit G s (s x).val x i:=by
  rintro (V|V)
  · have :=wins V;omega
  omega

theorem restore (V:chosen G s n x (skip i)) (H:¬hit G s (s x).val x i):
    chosen G s n x univ:=by
  obtain ⟨B,C⟩:=criterion.mp V
  refine criterion.mpr ⟨B,?_⟩
  intro j _
  by_cases E:j=i
  · exact E.symm ▸ H
  exact C _ (skip_mem.mpr E)

theorem decide_pair (V:chosen G s n (G.go i x) (skip i)) (H:s (G.go i x)≠s x):
    chosen G s n x univ ∨ chosen G s n (G.go i x) univ:=by
  by_cases E:hit G s (s (G.go i x)).val (G.go i x) i
  · rw [hit,G.back] at E
    rcases E with E|E
    · have R:=wins E
      have A:=wins V
      exact .inl (restore (criterion.mpr ⟨R.trans A,(criterion.mp E).2⟩) (late R))
    exact (H (Fin.ext E.symm)).elim
  exact .inr (restore V E)

def branch (G:Route α h):ℕ → α → Finset (Fin h) → Set α
  | 0,x,_=>{x}
  | n+1,x,I=>{y|y=x ∨ ∃i∈I,y∈branch G n (G.go i x) (skip i)}

theorem home (G:Route α h) (n:ℕ) (x:α) (I:Finset (Fin h)):x∈branch G n x I:=by
  cases n
  · exact rfl
  exact .inl rfl

theorem branch_mono (G:Route α h) (n:ℕ) (x:α) (I:Finset (Fin h)):
    branch G n x I⊆branch G (n+1) x I:=by
  induction n generalizing x I with
  | zero=>exact fun _ E=>.inl E
  | succ n ih=>
    rintro y (E|⟨i,U,W⟩)
    · exact .inl E
    exact .inr ⟨i,U,ih _ _ W⟩

theorem reads (G:Route α h) (n:ℕ) (x:α) (I:Finset (Fin h)):
    Reads (fun s=>chosen G s n x I) (branch G n x I):=by
  induction n generalizing x I with
  | zero=>exact fun _ _ _=>Iff.rfl
  | succ n ih=>
    intro f g E
    change chosen G f (n+1) x I ↔ chosen G g (n+1) x I
    rw [chosen,chosen,E _ (home G _ _ _)]
    refine or_congr (ih _ _ _ _ (fun y Y=>E _ (branch_mono _ _ _ _ Y)))
      (and_congr Iff.rfl (forall_congr' (fun i=>forall_congr' (fun M=>not_congr ?_))))
    have R (y) (Y:y∈branch G n (G.go i x) (skip i)):f y=g y:=E _ (.inr ⟨i,M,Y⟩)
    exact or_congr (ih _ _ _ _ R) (by rw [R _ (home G _ _ _)])

end
end Torus.Duplex.Forest
