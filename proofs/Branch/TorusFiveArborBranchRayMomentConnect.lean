import TorusFiveArborBranchRayMomentSeparate
namespace Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c q' w' : ℕ} {X Z:ℤ}


theorem shifts (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:2≤b) (A:x∈V) (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x):
    ∃S:Finset (ZMod p),Reciprocal.coverage p 2 U≤S.card ∧
      ∀t∈S,∀u:F,((slice r d x z V).filter
        (fun v=>digit p d r.val z x v-t*step p x v=u)).card=p^(b+1-3):=by
  obtain ⟨Y,B,C,D⟩:=Reciprocal.projected (a:=1) (by omega:b+1≥1+1)
    (P.hits _ A) (fun _ J _ T _=>P.closed H R J T)
  refine ⟨Y.image (fun i:ℕ=>(i:F)),?_,?_⟩
  · have I:Set.InjOn (fun i:ℕ=>(i:F)) Y:=by
      intro i X j Z W
      have K (a:ℕ) (E:a∈Y):((a:F).val)=a:=ZMod.val_natCast_of_lt (by
        have :=mem_range.mp (B E)
        rwa [pow_one] at this)
      exact (K i X).symm.trans ((congrArg ZMod.val W).trans (K j Z))
    rw [card_image_iff.mpr I]
    exact C
  intro t T u
  obtain ⟨v,M,rfl⟩:=mem_image.mp T
  obtain ⟨w,W,Q⟩:=D v M
  exact uniform H P R L A G W Q u

theorem many (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:2≤b) (A:x∈V) (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) {D:Finset (ZMod p)}
    (I:∀y∈slice r d x z V,step p x y∈D)
    (C:D.card≤Reciprocal.coverage p 2 U) (u:F):
    p∣((slice r d x z V).filter (fun y=>step p x y=u)).card:=by
  obtain ⟨_,K,W⟩:=shifts H P R L A G
  exact separate W I (C.trans K) u

theorem first (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:2≤b) (A:x∈V) (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x)
    (C:2≤Reciprocal.coverage p 2 U):
    ∑y∈slice r d x z V,step p x y=0:=by
  obtain ⟨_,K,W⟩:=shifts H P R L A G
  simpa using vanish W (by decide:0<1) (C.trans K)

end Torus.Pencil.Arbor.Depth.BranchRay.Moment
