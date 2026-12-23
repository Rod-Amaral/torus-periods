import TorusFiveArborWaveBudget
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

theorem totals (H:Feasible p₀ (a+1) (a+1+(b+1)) z) :
    (∑w∈Allowed p₀ (b+1),minimumPolicy p₀ (a+1) z x w.1 w.2)
      ≤ (a+1)*(p₀-1)*p₀^a+waste p₀ (a+1) b z x:=by
  rw [←total_eq H.lip a b x,waste,←sum_add_distrib]
  apply sum_le_sum
  intro w _
  apply Finset.sup_le
  intro y Y
  split
  next D=>exact le_gap (mem_range.mp Y) D _
  exact Nat.zero_le _

def increase (C:Policy 3) (σ:F):Policy 3:=
  fun x d r=>if (d,r)=(1,σ) then 9 else C x d r

theorem add_extra (E:Account 3 3 b 2 z C) (B:3≤b) (R:r≠0)
    (J:∀x<27,k≤C x 1 r) (D:∀x<27,(∑w∈Allowed 3 (b+1),C x w.1 w.2)≤63+k):
    Account 3 3 b 2 z (increase C r):=by
  refine ⟨?_,?_,?_⟩
  · intro d x y L u
    rw [increase,increase,E.local_eq L]
  · intro x X d u W
    obtain ⟨K,U⟩:=E.valid X W
    rw [increase]
    split
    · exact ⟨K.trans U,le_rfl⟩
    exact ⟨K,U⟩
  intro x X
  have K:(1,r)∈Allowed 3 (b+1):=allowed_iff.mpr ⟨by omega,.inl R⟩
  have U:=D _ X
  rw [←add_sum_erase _ _ K] at U ⊢
  have V:(∑w∈(Allowed 3 (b+1)).erase (1,r),increase C r x w.1 w.2)=
      ∑w∈(Allowed 3 (b+1)).erase (1,r),C x w.1 w.2:=by
    apply sum_congr rfl
    rintro ⟨d,u⟩ W
    exact ite_eq_right (mem_erase.mp W).1
  rw [V,increase,ite_eq_left rfl]
  have:=J x X
  dsimp only at U
  omega

end Torus.Pencil.Arbor.Depth.Wave
