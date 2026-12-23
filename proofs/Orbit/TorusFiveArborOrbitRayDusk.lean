import TorusFiveArborOrbitRayPackEight
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

abbrev Hue:=Fin 4

structure Net (α:Type) where
  edge:α→α→Prop
  sym:∀{x y},edge x y→edge y x
  no:∀x,¬edge x x

def near (G:Net α) (U:Finset α) (x:α):Finset α:=U.filter (G.edge x)

def Bound (G:Net α) (U:Finset α) (n:ℕ):Prop:=∀x∈U,(near G U x).card≤n

def Sparse (G:Net α) (U:Finset α):Prop:=
  ∀v∈U,∀W⊆near G U v,4≤W.card → ∃a∈W,∃b∈W,a≠b ∧ ¬G.edge a b

def Proper {β:Type} (G:Net α) (U:Finset α) (f:α→β):Prop:=
  ∀x∈U,∀y∈U,G.edge x y → f x≠f y

def Four (G:Net α) (U:Finset α):Prop:=∃f:α→Hue,Proper G U f

def Equal (G:Net α) (U:Finset α) (a b:α):Prop:=
  ∃f:α→Hue,Proper G U f ∧ f a=f b


variable {G:Net α} {f g:α→Hue}

theorem neighbors:y∈near G U x ↔ y∈U ∧ G.edge x y:=mem_filter

theorem near_mono (I:V⊆U) (x:α):near G V x⊆near G U x:=filter_subset_filter _ I

theorem Bound.mono (H:Bound G U n) (I:V⊆U):Bound G V n:=
  fun x X=>(card_le_card (near_mono I x)).trans (H _ (I X))

theorem Sparse.mono (H:Sparse G U) (I:V⊆U):Sparse G V:=by
  intro v M W L
  exact H v (I M) W (L.trans (near_mono I v))

theorem Proper.mono {β:Type} {f:α→β} (H:Proper G U f) (I:V⊆U):Proper G V f:=
  fun x X y Y=>H x (I X) y (I Y)

theorem spare {S:Finset Hue} (H:S.card<4):∃c:Hue,c∉S:=by
  by_contra! L
  have E:S=univ:=eq_univ_of_forall L
  rw [E,card_univ,Fintype.card_fin] at H
  omega

theorem paint (H:Proper G (U.erase x) f) (T:( (near G U x).image f).card<4):
    ∃g:α→Hue,Proper G U g ∧ ∀y,y≠x → g y=f y:=by
  obtain ⟨c,C⟩:=spare T
  let g:=fun y=>if y=x then c else f y
  have V (y) (Y:y∈U) (E:G.edge x y):g x≠g y:=by
    have N:y≠x:=fun e=>G.no _ (e ▸ E)
    simp only [g,ite_eq_left rfl,ite_eq_right N]
    exact fun h=>C (mem_image.mpr ⟨y,neighbors.mpr ⟨Y,E⟩,h.symm⟩)
  refine ⟨g,?_,fun y D=>ite_eq_right D⟩
  intro a A b B E
  by_cases P:a=x
  · subst a;exact V b B E
  by_cases Q:b=x
  · subst b;exact (V _ A (G.sym E)).symm
  simp only [g,ite_eq_right P,ite_eq_right Q]
  exact H _ (mem_erase.mpr ⟨P,A⟩) _ (mem_erase.mpr ⟨Q,B⟩) E

end
end Torus.Duplex.Dusk
