import TorusFiveArborWaveAccept
namespace Torus.Pencil.Arbor.Depth.Wave
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Fuse Torus.Pencil.Fuse.Wing Torus.Pencil.Fuse.Arbor
variable {x y d a b t n j k s : ℕ} {z : ℕ→ℤ} {C:Policy 3}
local notation "F" => ZMod 3
variable {i l r h u o : ZMod 3}
open Torus.Pencil.Fuse.Envelope
variable {f:ℕ→ZMod 3} {v w m:ZMod 3}
open Torus.Pencil.Fuse.Arbor.BranchRay
variable {M:Map'} {q e A B p P Q X Y:ℕ}
variable {S:F→Fin 24}
open Torus.Pencil.Arbor.Depth.Globe
open Torus.Pencil.Arbor.Depth.BranchRay.Early
variable {m₀:ℕ}
variable {p₀:ℕ} [Fact p₀.Prime] {ρ σ:ZMod p₀} {I O:ℤ}

def liftTwo (C:Policy 3) (σ:F):Policy 3:=
  fun x d r=>if (d,r)=(2,σ) then min 9 (C x d r+2) else C x d r

theorem add_two (E:Account 3 3 b 2 z C) (B:3≤b) (R:r≠0)
    (D:∀x<27,(∑w∈Allowed 3 (b+1),C x w.1 w.2)≤70):
    Account 3 3 b 2 z (liftTwo C r):=by
  refine ⟨?_,?_,?_⟩
  · intro d x y L u
    rw [liftTwo,liftTwo,E.local_eq L]
  · intro x X d u W
    obtain ⟨K,U⟩:=E.valid X W
    change C x d u≤9 at U
    rw [liftTwo]
    split <;> omega
  intro x X
  have K:(2,r)∈Allowed 3 (b+1):=allowed_iff.mpr ⟨by omega,.inl R⟩
  have U:=D _ X
  rw [←add_sum_erase _ _ K] at U ⊢
  have V:(∑w∈(Allowed 3 (b+1)).erase (2,r),liftTwo C r x w.1 w.2)=
      ∑w∈(Allowed 3 (b+1)).erase (2,r),C x w.1 w.2:=by
    apply sum_congr rfl
    rintro ⟨d,u⟩ W
    exact ite_eq_right (mem_erase.mp W).1
  rw [V,liftTwo,ite_eq_left rfl]
  dsimp only at U ⊢
  omega

theorem equal_five (H:Feasible 3 3 (b+4) z) (E:Account 3 3 b 2 z C)
    (Q:¬Quiet 3 3 z) (B:3≤b)
    (D:∀x<27,(∑w∈Allowed 3 (b+1),C x w.1 w.2)≤70):
    C 0 2 1=5 ∧ C 0 2 2=5:=by
  have A:=(summary27 H (add_two E B one_ne_zero D) Q B).2.1
  have K:=(summary27 H (add_two E B (by decide:(2:F)≠0) D) Q B).2.2.1
  rw [liftTwo,ite_eq_left rfl] at A K
  obtain ⟨_,_,_,X,Y,_⟩:=summary27 H E Q B
  omega

def regular (M:Map') : Prop :=
  (∀i u:F,points (M i u)=0 ∨ points (M i u)=4 ∨ points (M i u)=5) ∧
  (∀u:F,quantity M u=0 ∨ ∀i:F,4≤points (M i u) ∧ points (M i u)≤5)
instance (M:Map'):Decidable (regular M):=by unfold regular;infer_instance

set_option maxHeartbeats 4200000 in
theorem regular_grid : ∀a b c:Fin 12,
    let M:=grid (minor a) (minor b) (minor c)
    possible M → peakBeam M 1≤5 → peakBeam M 2≤5 → regular M:=by
  decide +kernel

end Torus.Pencil.Arbor.Depth.Wave
