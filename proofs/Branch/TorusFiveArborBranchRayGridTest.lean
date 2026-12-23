import TorusFiveArborBranchRayGridCash
namespace Torus.Pencil.Fuse.Arbor.BranchRay
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def compatible (a b:K→K):Prop :=
  ∀i:K,let M:=loadMap (ideal a b)
    let s:=beam M i (a i) 1
    let t:=beam M i (a i) 2
    s≤9 ∧ t≤9 ∧ if a i=b i then s≤3 ∧ t≤3 else
      ∀j:K,let p:=beam M j (b j) 1
        let q:=beam M j (b j) 2
        (s=0 ∨ p≤s) ∧ (t=0 ∨ q≤t) ∧ (p≤s ∨ q≤t)

instance (a b:K→K):Decidable (compatible a b):=by unfold compatible;infer_instance

theorem test (a b:K→K) (V:fitsRow (ideal a b) x y (54-x-y) id)
    (X:x≤9) (Y:y≤9):compatible a b:=by
  intro i
  obtain ⟨L,R,U,W⟩:=major_cost a b V X Y i
  refine ⟨L.trans X,R.trans Y,?_⟩
  split
  next E=>exact (U E).2.2
  next E=>
    intro j
    have H:∀a b:K,0<points (stamp a b b):=by decide
    obtain ⟨P,Q,_⟩:=V j (b j) (H _ _)
    obtain ⟨C,D,F⟩:=W E
    exact ⟨C.imp_right (fun T=>P.trans_eq T),D.imp_right (fun T=>Q.trans_eq T),
      F.imp (fun T=>P.trans_eq T) (fun T=>Q.trans_eq T)⟩

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem test_table : ∀u v w h j k:K,
    compatible (triple u v w) (triple h j k) →
      ∀i:K,triple u v w i=u ∧ triple h j k i=u:=by decide +kernel

theorem unique (a b:K→K) (V:fitsRow (ideal a b) x y (54-x-y) id)
    (X:x≤9) (Y:y≤9):∀i:K,a i=a 0 ∧ b i=a 0:=by
  have E:=test_table (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
  rw [triple_eta,triple_eta] at E
  exact E (test a b V X Y)
end Torus.Pencil.Fuse.Arbor.BranchRay
