import TorusFiveArborPrints
import TorusFiveArborBars
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

def prevents (v:Vec) (x y m:ℕ):Prop :=
  ∃a∈bars, v=a.1 ∧ a.2.1≤9 ∧ a.2.2.1≤9 ∧ m≤a.2.2.2 ∧
   ((x≤a.2.1 ∧ y≤a.2.2.1) ∨ (x≤a.2.2.1 ∧ y≤a.2.1))

def atTwin (b c:Vec × Vec):Prop :=
   let X:=12+b.1.2.1+c.1.2.2
   let Y:=12+b.1.2.2+c.1.2.1
   X≤27 → Y≤27 →
   prevents b.2 ((X-c.1.2.1)/3) ((Y-c.1.2.2)/3) ((135-(X+Y)-(c.1.1+18))/3)

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

instance (v:Vec) (x y m:ℕ):Decidable (prevents v x y m):=by unfold prevents;infer_instance
instance (b c:Vec × Vec):Decidable (atTwin b c):=by unfold atTwin;infer_instance

theorem twinBlocked : ∀b∈records,∀c∈records,atTwin b c:=by decide +kernel

theorem barred.swap {s t m:ℕ} {l:Vec} (X:barred l s t m):barred l t s m:=by
  obtain ⟨A,D,E,U⟩:=X
  exact ⟨A,D,E,fun a p b q c r=>(U a p b q c r).symm⟩

theorem impossibleAt {R:K→ℕ} {m:ℕ} (H:∀i:K,pool (R i)≠[] → encode (layout z C h p d i)∈pool (R i))
    (W:fitsRow (layout z C h p d) x y m id) (Q:prevents (arrangementOf R) x y m):False:=by
  obtain ⟨a,A,T,E,F,G,U⟩:=Q
  have B:=barsSound a A
  rw [←T] at B
  rcases U with ⟨X,Y⟩|⟨X,Y⟩
  · exact barRule B H (relaxRow W X Y E F G) rfl rfl rfl
  exact barRule B.swap H (relaxRow W X Y F E G) rfl rfl rfl

#print axioms twinBlocked
#print axioms impossibleAt

end Torus.Pencil.Fuse.Arbor
