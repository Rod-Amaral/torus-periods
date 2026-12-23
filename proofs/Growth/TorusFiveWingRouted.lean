import TorusFiveWingLayout
import TorusFiveWingRuling
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

variable {R:K→ℕ}
theorem in_order (M:Map') (i:K):
    trio (encode (M i)) (encode (M (i+1))) (encode (M (i-1)))=shiftRows M i:=by
  funext j
  unfold trio
  rw [decode,decode,decode]
  rcases digits j with rfl|rfl|rfl
  · exact (congrArg M (add_zero i)).symm
  · rfl
  exact congrArg M ((by decide:∀i:K,i-1=i+2) i)

theorem ShapesValid.rule {g a b:ℕ} (T:ShapesValid g a b)
    (H:LegalRows R M) (P:layout R a b) (A:within M x y) (X:x≤9) (Y:y≤9):
    ruling g x y=true:=by
  obtain ⟨i,U,V,W⟩:=H.options P
  by_contra! L
  have D:=T _ U _ V _ W ⟨x,by omega⟩ ⟨y,by omega⟩ (by simpa using L)
  rw [in_order] at D
  exact D (cyclic A i)

theorem rule_7 (H:LegalRows R M) (A:within M x y) (X:x≤9) (Y:y≤9):
    ruling (classOf R) x y=true:=by
  rcases patterns H with ⟨P,Q⟩|⟨P,Q⟩|⟨P,Q⟩|⟨P,Q⟩|⟨P,Q⟩|⟨P,Q⟩|P|P
  · rw [P];exact ShapesValid.rule r113 H Q A X Y
  · rw [P];exact ShapesValid.rule r133 H Q A X Y
  · rw [P];exact ShapesValid.rule r333 H Q A X Y
  · rw [P];exact ShapesValid.rule r344 H Q A X Y
  · rw [P];exact ShapesValid.rule r446 H Q A X Y
  · rw [P];exact ShapesValid.rule r566 H Q A X Y
  · obtain ⟨B,C⟩:=simultaneous A H.fit (by rw [H.twenty_seven P];decide)
    rw [P]
    simp [ruling,B,C]
  obtain ⟨a,b,c,d,e,f,g⟩:=P
  simp [ruling,a,b,c,d,e,f,g]

def AllowedDesign (M:Map'):Prop:=
  ∀h u:K,0<unitsFor (M h u) →
    let x:=beam (populations M) h u 1
    let y:=beam (populations M) h u 2
    x≤9 ∧ y≤9 ∧ ruling (M h u) x y=true
instance (M:Map'):Decidable (AllowedDesign M):=by unfold AllowedDesign;infer_instance

theorem allowed_design (H:Feasible 3 4 9 z) (E:SameBase (trim z) p):
    AllowedDesign (design (trim z) p):=by
  intro h u L x y
  obtain ⟨X,Y⟩:=price_at H E _ _ L
  have Q:LegalRows (tokens (counts (trim z) h p 2) u) (lines (trim z) h (augment p 2 u) 1):=
    fun i=>registered_for H E h i u
  exact ⟨X,Y,rule_7 Q (within_for H E h u) X Y⟩

#print axioms allowed_design

end Torus.Pencil.Fuse.Wing
