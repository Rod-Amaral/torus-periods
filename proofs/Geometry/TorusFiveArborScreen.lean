import TorusFiveArborOrient
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def reject (m n x y:ℕ):Prop :=
  ∀a∈bundles m,orderOK a.1 → ∀b∈bundles n,∀c∈bundles n,
    works a b c x y → works b c a x y → works c a b x y → False

set_option synthInstance.maxSize 5000
instance (m n x y:ℕ):Decidable (reject m n x y):=by unfold reject;infer_instance

theorem reject.elim {m n:ℕ} (W:reject m n x y) (V:reject m n y x) (X:m≤9) (Y:n≤9)
    (L:permits M x y) (P:arrangementOf (M i)∈forms m)
    (Q:arrangementOf (M (i+1))∈forms n) (R:arrangementOf (M (i-1))∈forms n):False:=by
  obtain ⟨N,x',y',J,H,T,U⟩:=orientBy L i
  have K0:reject m n x' y':=by
    rcases J with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact W
    exact V
  obtain ⟨a,A,D⟩:=bundled X (N i) (by rwa [T])
  obtain ⟨b,B,E⟩:=bundled Y (N (i+1)) (by rwa [T])
  obtain ⟨c,C,F⟩:=bundled Y (N (i-1)) (by rwa [T])
  rw [D.2] at U
  apply K0 a A U b B c C (works_at H D E F)
  · apply works_at H E
    · rwa [(by decide:∀i:K,i+1+1=i-1) i]
    rwa [add_sub_cancel_right]
  apply works_at H F
  · rwa [sub_add_cancel]
  rwa [(by decide:∀i:K,i-1-1=i+1) i]



set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem test54 : reject 9 5 4 4:=by decide +kernel
theorem test58 : reject 9 5 8 8:=by decide +kernel
#print axioms reject.elim
#print axioms test54
#print axioms test58

end Torus.Pencil.Fuse.Arbor
