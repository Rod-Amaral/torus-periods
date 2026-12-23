import TorusFiveWingField
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def charging (k s t v:ℕ):Prop :=
  0<points k → s≤9 ∧ t≤9 ∧ v+3*ask k (slot s) (slot t)≤27
instance (k s t v:ℕ):Decidable (charging k s t v):=by unfold charging;infer_instance

def payable (M:Map') (x y v:ℕ):Prop:=
   ∀i u:K,charging (M i u) (x+beam (loadMap M) i u 1) (y+beam (loadMap M) i u 2)
      (v+beam (loadMap M) i u 0)
instance (M:Map') (x y v:ℕ):Decidable (payable M x y v):=by unfold payable;infer_instance

theorem granular {s t v:ℕ} (cap:FitsSlots 3 4 4 z) (u:K)
    (X:3*s≤outside z h i (augment p 4 u) 3 1+2)
    (Y:3*t≤outside z h i (augment p 4 u) 3 2+2)
    (Z:3*v≤outside z h i (augment p 4 u) 3 0+2):
    charging (future z h i p 2 u) s t v:=by
  intro G
  rw [future_size] at G
  let q:=augment p 4 u
  have V:ActiveAt z h i q 3:=(active _ _ _ _ 3).mpr G
  have A:=cover_cost cap (by decide:3≤4) V 1 (.inl (by decide))
  have B:=cover_cost cap (by decide:3≤4) V 2 (.inl (by decide))
  obtain ⟨S,P⟩:=pack cap h i q (by decide:2≤4)
  have D:outside z h i q 3 0+9*Demand S (left z h i q 3 1) (left z h i q 3 2)≤81:=
    pending cap (by decide) P V
  have L:=refines_at (p:=p) (u:=u) cap (by decide:2≤4) (S:=S) P
  have J (n:ℕ):slot n≤3:=by unfold slot;omega
  have R:=relax P.rows (show left z h i q 3 1≤slot s by unfold q left slot;omega)
    (show left z h i q 3 2≤slot t by unfold q left slot;omega) (J s) (J t)
  have T:=((decrease L (J s) (J t)).2.trans R)
  rw [quote_for _ _ _ _ _ _ (J s) (J t)]
  unfold q at D T A B
  omega

theorem pay {v:ℕ} (cap:FitsSlots 3 4 4 z)
    (X:3*x≤farther z h p 3 1+2) (Y:3*y≤farther z h p 3 2+2) (Z:3*v≤farther z h p 3 0+2):
    payable (lines z h p 2) x y v:=by
  intro i u
  rw [load_lines]
  apply granular cap
  · rw [at_digit z h i p 3 u 1];norm_num;omega
  · rw [at_digit z h i p 3 u 2];norm_num;omega
  rw [at_digit z h i p 3 u 0];norm_num;omega

#print axioms pay

end Torus.Pencil.Fuse.Wing
