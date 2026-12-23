import TorusFiveArborBoxMixture
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

theorem second_of_pair (G:V.card=2) (I:i∈V):
    ∃j∈V,i≠j ∧ ∀l∈V,l≠i → l=j:=by
  obtain ⟨x,y,D,rfl⟩:=card_eq_two.mp G
  simp only [mem_insert,mem_singleton] at I ⊢
  rcases I with rfl|rfl
  · exact ⟨y,.inr rfl,D,fun _ e ne=>e.resolve_left ne⟩
  exact ⟨x,.inl rfl,D.symm,fun _ e ne=>e.resolve_right ne⟩

theorem Family.base (hr:1<r) (hp:p.Prime) (H:Family r p a f V)
    (I:i∈V) (J:j∈V) (D:label f p i≠label f p j):
    ∃u v,Local (p^a) u ∧ Local r v ∧
      ∃x∈pick r v f (pick (p^a) u f V),∃y∈pick r v f (pick (p^a) u f V),
        label f p x≠label f p y:=by
  obtain ⟨u,U,E⟩:=mixing (f:=f) (V:=V) hp (constant (p^a) (f i).1)
    (constant _ (f j).1) (label f p i)
  have X:i∈pick (p^a) u f V:=(E i).mpr (by rw [ite_eq_left rfl];exact mem_filter.mpr ⟨I,.refl _⟩)
  have Y:j∈pick (p^a) u f V:=(E j).mpr (by rw [ite_eq_right D.symm];exact mem_filter.mpr ⟨J,.refl _⟩)
  obtain ⟨x,A,y,B,F,G⟩:=(H _ U).varies hr X Y _ D
  obtain ⟨v,W,K,L⟩:=G.both (by omega) A B
  exact ⟨u,v,U,W,x,K,y,L,F⟩

def sameSide (p r:ℕ) (f:ι→Point) (i j k:ι):Prop:=
  if label f p k=label f p i then Apart r f j k else ¬Apart r f i k

#print axioms Family.base

end Box

end Torus.Projection
