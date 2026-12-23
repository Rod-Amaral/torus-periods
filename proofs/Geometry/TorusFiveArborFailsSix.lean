import TorusFiveArborReportSix
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def escapes6 (n a b x y:ℕ) : Prop :=
  0<n →
  a≤x ∧ b≤y ∧
  (∀w∈bill6, n=w.1 →
    ¬ ((90-((x-2-a)+(y-2-b)))/3≤w.2.2.2 ∧
      (((x-a)/3≤w.2.1 ∧ (y-b)/3≤w.2.2.1) ∨ ((y-b)/3≤w.2.1 ∧ (x-a)/3≤w.2.2.1)))) ∧
  ¬ (n=18 ∧ x-a≤18 ∧ y-b≤18 ∧ 32≤(x-2-a)+(y-2-b))
def rowEscapes (a b c:Vec) (x y:ℕ):Prop :=
  escapes6 a.1 (b.2.1+c.2.2) (b.2.2+c.2.1) x y ∧
  escapes6 a.2.1 (b.2.2+c.1) (b.1+c.2.2) x y ∧
  escapes6 a.2.2 (b.1+c.2.1) (b.2.1+c.1) x y

def fails6 (x y:ℕ):Prop:=
  ∀a∈matrix6,a.1≤a.2.1 → a.1≤a.2.2 → ∀b∈matrix6,∀c∈matrix6,
    rowEscapes a b c x y → rowEscapes b c a x y → rowEscapes c a b x y → False

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

instance (n a b x y:ℕ):Decidable (escapes6 n a b x y):=by unfold escapes6;infer_instance
instance (a b c:Vec) (x y:ℕ):Decidable (rowEscapes a b c x y):=by unfold rowEscapes;infer_instance
instance (x y:ℕ):Decidable (fails6 x y):=by unfold fails6;infer_instance

theorem failsFull : fails6 27 27:=by decide +kernel
theorem failsLow : fails6 18 18:=by decide +kernel
theorem failsHigh : fails6 27 18:=by decide +kernel
theorem failsHalf : fails6 18 27:=by decide +kernel

#print axioms failsFull
#print axioms failsLow
#print axioms failsHigh
#print axioms failsHalf

end Torus.Pencil.Fuse.Arbor
