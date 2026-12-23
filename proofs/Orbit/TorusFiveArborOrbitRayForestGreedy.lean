import TorusFiveArborOrbitRayForestWinning
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {s:Time α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)}

open Dusk
variable {t l:ℕ} {U:Finset α}

def graph (G:Route α h):Net α where
  edge x y:=x≠y ∧ ∃i,G.go i x=y
  sym:=by
    rintro x y ⟨E,i,rfl⟩
    exact ⟨E.symm,i,G.back i x⟩
  no:=by rintro x ⟨E,_⟩;exact E rfl

theorem available {S:Finset (Fin (r+2))} (H:S.card≤r+1):∃c,c∉S:=by
  by_contra! L
  rw [eq_univ_of_forall L,card_univ,Fintype.card_fin] at H
  omega

variable [DecidableEq α]

theorem greedy {Γ:Net α} (B:Bound Γ U (r+1)):∃f:α → Fin (r+2),Proper Γ U f:=by
  induction U using Finset.induction_on with
  | empty=>exact ⟨fun _=>0,by simp [Proper]⟩
  | @insert x U X ih=>
    obtain ⟨f,K⟩:=ih (B.mono (subset_insert _ _))
    let S:=near Γ (insert x U) x
    obtain ⟨c,C⟩:=available (card_image_le (s:=S) (f:=f) |>.trans (B x (mem_insert_self _ _)))
    let g:=fun y=>if y=x then c else f y
    have V (y) (Y:y∈insert x U) (E:Γ.edge x y):g x≠g y:=by
      have N:y≠x:=fun e=>Γ.no _ (e ▸ E)
      simp only [g,ite_eq_left rfl,ite_eq_right N]
      exact fun h=>C (mem_image.mpr ⟨y,neighbors.mpr ⟨Y,E⟩,h.symm⟩)
    refine ⟨g,?_⟩
    intro a A b D E
    by_cases P:a=x
    · subst a;exact V b D E
    by_cases Q:b=x
    · subst b;exact (V _ A (Γ.sym E)).symm
    simp only [g,ite_eq_right P,ite_eq_right Q]
    exact K _ ((mem_insert.mp A).resolve_left P) _ ((mem_insert.mp D).resolve_left Q) E

variable [Fintype α]

def rest (G:Route α h) (n:ℕ) (f:Sample α h t):Finset α:=event (blank G n f)

theorem low {f:Sample α h t} (L:∀x,blank G n f x →
    (univ.filter (fun i=>blank G n f (G.go i x))).card<r+2):
    Bound (graph G) (rest G n f) (r+1):=by
  intro x X
  let V:=univ.filter fun i=>blank G n f (G.go i x)
  have E:V.card<r+2:=L x (member.mp X)
  apply le_trans _ (show V.card≤r+1 by omega)
  apply le_trans _ (card_image_le (s:=V) (f:=fun i=>G.go i x))
  apply card_le_card
  intro y Y
  obtain ⟨W,_,i,rfl⟩:=neighbors.mp Y
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,member.mp W⟩,rfl⟩

end
end Torus.Duplex.Forest
