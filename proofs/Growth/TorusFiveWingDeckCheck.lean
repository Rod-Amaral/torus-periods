import TorusFiveWingDeck
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def permitted (a:Letter):Prop:=∀b c:Letter,∀g∈changes (key (kind a) (kind b) (kind c)),
  ∀x y:Fin 4,deck (pointCode g x y)≠[] → ∀r s t:K,let M:=picture a b c r s t
    space M x y → encode (childKey M x y)∈deck (pointCode g x y)
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192
instance (a:Letter):Decidable (permitted a):=by unfold permitted;infer_instance
theorem dk0 : permitted 0:=by decide +kernel
theorem dk1 : permitted 1:=by decide +kernel
theorem dk2 : permitted 2:=by decide +kernel
theorem dk3 : permitted 3:=by decide +kernel
theorem dk4 : permitted 4:=by decide +kernel
theorem dk5 : permitted 5:=by decide +kernel
theorem dk6 : permitted 6:=by decide +kernel

theorem dk_all (a:Letter):permitted a:=by
  fin_cases a
  · exact dk0
  · exact dk1
  · exact dk2
  · exact dk3
  · exact dk4
  · exact dk5
  · exact dk6

theorem deck_rule {R S:K→ℕ} (H:Cells M S) (L:Refines R S)
    (X:x≤3) (Y:y≤3) (V:space M x y):
    rowLaw (classOf R) x y (encode (childKey M x y)):=by
  intro Q
  obtain ⟨a,b,c,A,B,C,rfl⟩:=H.names
  obtain ⟨r,s,t,rfl⟩:=as_picture A B C
  have P:=changesFor L X Y Q
  exact dk_all a b c _ P ⟨_,Nat.lt_succ_iff.mpr X⟩ ⟨_,Nat.lt_succ_iff.mpr Y⟩ Q r s t V

#print axioms deck_rule

end Torus.Pencil.Fuse.Wing
