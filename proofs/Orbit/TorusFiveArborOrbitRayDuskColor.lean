import TorusFiveArborOrbitRayDuskScore
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

variable {G:Net α} {f:α→Fin n}

theorem minimum (U:Finset α) (G:Net α) [Fintype α] (P:0<n):
    ∃f:α→Fin n,∀g:α→Fin n,score G U f≤score G U g:=by
  obtain ⟨f,_,H⟩:=exists_min_image (univ:Finset (α→Fin n)) (score G U)
    ⟨fun _=>⟨0,P⟩,mem_univ _⟩
  exact ⟨f,fun g=>H g (mem_univ g)⟩

theorem shrink (G:Net α) (f:α→Fin n) (x:α) (u:Fin n):
    qty G (U.erase x) f x u=qty G U f x u:=by
  have E:near G (U.erase x) x=near G U x:=by
    apply Subset.antisymm (near_mono (erase_subset ..) x)
    intro y Y
    obtain ⟨I,H⟩:=neighbors.mp Y
    exact neighbors.mpr ⟨mem_erase.mpr ⟨fun e=>G.no _ (e ▸ H),I⟩,H⟩
  rw [qty,qty,E]

theorem local_min (H:∀g:α→Fin n,score G U f≤score G U g) (X:x∈U) (u:Fin n):
    qty G U f x (f x)≤qty G U f x u:=by
  let g:=fun y=>if y=x then u else f y
  have E:∀y∈U.erase x,g y=f y:=fun _ Y=>ite_eq_right (mem_erase.mp Y).1
  have V:=H g
  have O:x∉U.erase x:=by simp
  have A:=added G f O
  have B:=added G g O
  rw [insert_erase X,shrink] at A
  rw [insert_erase X,score_same E,qty_same E,show g x=u by simp [g],shrink] at B
  omega

theorem layers (H:∀g:α→Fin n,score G U f≤score G U g) (D:Bound G U (5*n-1))
    (P:0<n) (u:Fin n):Bound G (part U f u) 4:=by
  intro x X
  obtain ⟨A,B⟩:=mem_filter.mp X
  rw [slice,←B]
  by_contra! R
  have V:=sum_le_sum (s:=univ) (fun v (_:v∈(univ:Finset (Fin n)))=>
    (show 5≤qty G U f x (f x) by omega).trans (local_min H A v))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,qty_sum] at V
  have :=D x A
  omega

theorem coloring [Fintype α] (P:0<n) (D:Bound G U (5*n-1)) (S:Sparse G U):
    ∃f:α→Fin n×Hue,Proper G U f:=by
  obtain ⟨f,Z⟩:=minimum U G P
  have L (u:Fin n):∃g:α→Hue,Proper G (part U f u) g:=
    four (layers Z D P u) (S.mono (filter_subset _ _))
  choose g H using L
  refine ⟨fun x=>(f x,g (f x) x),?_⟩
  intro x X y Y E M
  obtain ⟨A,B⟩:=Prod.mk.inj M
  rw [←A] at B
  exact H (f x) x (mem_filter.mpr ⟨X,rfl⟩) y (mem_filter.mpr ⟨Y,A.symm⟩) E B

end
end Torus.Duplex.Dusk
