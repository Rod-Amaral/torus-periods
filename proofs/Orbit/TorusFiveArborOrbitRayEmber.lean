import TorusFiveArborOrbitRayDuskBridge
namespace Torus.Duplex.Dusk
open Finset Ridge.Rivulet
open scoped Classical
noncomputable section
variable {q h n:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

abbrev Spot (q:ℕ):=ZMod q×ZMod q

def outside (p:Spot q):Prop:=p.1^2≠p.2

def turn (p:Spot q):G q:=Ridge.Mist.ray p.1 p.2

def sees (p:Spot q) (x y:F):Prop:=x≠y ∧ p.2=(x+y)*p.1-x*y


variable {p r s:Spot q} {S:Finset (Spot q)} {x y z a b c d:ZMod q}

theorem sees.flip (H:sees p x y):sees p y x:=
  ⟨H.1.symm,by rw [H.2];ring⟩

theorem sees.send (H:sees p x y) (O:outside p):
    act (turn p) (some x)=some y:=by
  have E:x≠p.1:=by
    intro W
    apply O
    rw [H.2,W]
    ring
  rw [turn,Ridge.Mist.ray_value O E,Option.some.injEq,div_eq_iff (sub_ne_zero.mpr E),H.2]
  ring

theorem sees.uniq (H:sees p x y) (J:sees p x z) (O:outside p):y=z:=
  Option.some.inj ((H.send O).symm.trans (J.send O))

theorem sees.anchor (H:sees p x y) (O:outside p):x≠p.1:=by
  intro E
  have U:=H.send O
  rw [E,turn,Ridge.Mist.ray_pole O] at U
  contradiction

def graph (S:Finset (Spot q)):Net F where
  edge x y:=∃p∈S,sees p x y
  sym:=by rintro x y ⟨p,I,H⟩;exact ⟨p,I,H.flip⟩
  no:=by rintro x ⟨p,_,H⟩;exact H.1 rfl

theorem degree (O:∀p∈S,outside p):Bound (graph S) univ S.card:=by
  intro x _
  refine (card_le_card (t:=S.image (fun p=>(act (turn p) (some x)).getD 0)) ?_).trans card_image_le
  intro y Y
  obtain ⟨p,I,H⟩:=(neighbors.mp Y).2
  exact mem_image.mpr ⟨p,I,by simp [H.send (O p I)]⟩

theorem insert_edge:(graph (insert p S)).edge x y ↔ sees p x y ∨ (graph S).edge x y:=by
  simp [graph]

theorem chord (E:x≠y) (M:(y-x)*(p.2-x^2)=(y^2-x^2)*(p.1-x)):sees p x y:=by
  refine ⟨E,mul_left_cancel₀ (sub_ne_zero.mpr E.symm) ?_⟩
  linear_combination M

end
end Torus.Duplex.Dusk
