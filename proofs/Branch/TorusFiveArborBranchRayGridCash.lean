import TorusFiveArborBranchRayGridShape
namespace Torus.Pencil.Fuse.Arbor.BranchRay
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem cost_table : ∀u v:Fin 4,
    (2≤u.val ∧ 2≤v.val ∨ ask 555 u v=17) ∧
    ((u.val=3 ∧ v.val=3 ∧ ask 44 u v=7) ∨
      ((u.val=3 ∨ v.val=3) ∧ ask 44 u v=9) ∨ ask 44 u v=12):=by decide +kernel

theorem demand {q s a b:ℕ} (X:x≤9) (Y:y≤9)
    (Q:q+s+a=18) (L:s≤x) (R:a≤y)
    (D:q+3*ask b (slack x s) (slack y a)≤54-x-y):
    (b=555→6≤x ∧ 6≤y ∧ s≤3 ∧ a≤3) ∧
    (b=44→(s=0 ∨ x=s) ∧ (a=0 ∨ y=a) ∧ (x=s ∨ y=a)):=by
  unfold slack at D
  have K:=cost_table ⟨(x-s)/3,by omega⟩ ⟨(y-a)/3,by omega⟩
  dsimp only at K
  constructor
  · intro E
    subst b
    omega
  intro E
  subst b
  omega

theorem major_cost (a b:K→K) (V:fitsRow (ideal a b) x y (54-x-y) id)
    (X:x≤9) (Y:y≤9) (i:K):
    let s:=beam (loadMap (ideal a b)) i (a i) 1
    let t:=beam (loadMap (ideal a b)) i (a i) 2
    s≤x ∧ t≤y ∧ (a i=b i→6≤x ∧ 6≤y ∧ s≤3 ∧ t≤3) ∧
      (a i≠b i→(s=0 ∨ x=s) ∧ (t=0 ∨ y=t) ∧ (x=s ∨ y=t)):=by
  have U:∀a b:K,0<points (stamp a b a):=by decide
  obtain ⟨L,R,W⟩:=V i (a i) (U _ _)
  have D:=demand (b:=ideal a b i (a i)) X Y (beam_total a b i (a i)) L R W
  exact ⟨L,R,fun E=>D.1 (by simp [ideal,stamp,E]),fun E=>D.2 (by simp [ideal,stamp,E])⟩
end Torus.Pencil.Fuse.Arbor.BranchRay
