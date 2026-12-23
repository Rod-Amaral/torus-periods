import TorusFiveArborOrbitRaySpringMany
namespace Torus.Near.Trit.Twin
open Digits Duplex Finset Ovals
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z N:ℕ} {I J:Type}
local notation "F" => ZMod 3


def May (s e:I→Fin 2) (w:I→J) (i j k:I):Prop:=
  s i≠s j→(w i,e i)=(w j,e j)→(w i,e i)=(w k,e k)

def Sound (b:ℕ) (f:I→Point) (s e:I→Fin 2) (w:I→J):Prop:=
  (∀i j:I,i≠j→w i=w j→((f i).1:F)=((f j).1:F)→s i≠s j ∧ e i=e j) ∧
  ∀i j k:I,i≠j→i≠k→j≠k→w i=w j→May s e w i j k→May s e w j k i→May s e w k i j→
    (((f i).1:F)≠((f j).1:F) ∨ (w j=w k ∧ ((f j).1:F)≠((f k).1:F))) ∧
    ¬Line 3 (3^(b+1)) (f i) (f j) (f k)

def Panel (b t N:ℕ):Prop:=
  ∃f:Fin N→Point, ∃s e:Fin N→Fin 2,∃w:Fin N→Fin t,Sound b f s e w

theorem panel [Fintype I] [Fintype J] {f:I→Point} {s e:I→Fin 2} {w:I→J}
    (R:Sound b f s e w) (cnt:N≤Fintype.card I) (cols:Fintype.card J≤t):
    Panel b t N:=by
  obtain ⟨g⟩:Nonempty (Fin N ↪ I):=Function.Embedding.nonempty_of_card_le (by simpa using cnt)
  obtain ⟨m⟩:Nonempty (J ↪ Fin t):=Function.Embedding.nonempty_of_card_le (by simpa using cols)
  have V {i j k:Fin N} (H:May (s ∘ g) (e ∘ g) (m ∘ w ∘ g) i j k):
      May s e w (g i) (g j) (g k):=by
    simp [May] at H ⊢
    exact H
  refine ⟨f ∘ g,s ∘ g,e ∘ g,m ∘ w ∘ g,?_,?_⟩
  · intro i j X E
    exact R.1 _ _ (g.injective.ne X) (m.injective E)
  intro i j k X Y Z D A B C
  have K:=R.2 _ _ _ (g.injective.ne X) (g.injective.ne Y) (g.injective.ne Z)
    (m.injective D) (V A) (V B) (V C)
  simpa using K

end Torus.Near.Trit.Twin
