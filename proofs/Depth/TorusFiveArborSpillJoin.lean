import TorusFiveArborSpillFour
namespace Torus.Pencil.Arbor.Depth.Spill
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
variable {g:ℕ→ZMod 3}
open Torus.Pencil.Arbor.Depth.Lens Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Arbor.Depth.Wave
variable {c e₀ j₀ t₀ r₀:ZMod 3} {α β:F→F}
open Torus.Pencil.Arbor.Depth.Stream

abbrev node (z:ℕ→ℤ) (i j:F):=child (child z i) j

theorem join (L:Lip 3 z) (B:1≤b) (Q:Quiet 3 a (node z i j₀))
    (Q':Quiet 3 a (Torus.Tree.cut 3 a (node z i j₀))) (_X:x<3^a):
    (∑w∈basic,gap (a+2) w.1 w.2 z (put i (put j₀ x))) +
    9*waste 3 a b (node z i j₀) x≤waste 3 (a+2) b z (put i (put j₀ x)):=by
  rw [waste,waste,mul_sum]
  apply join_bound (basic_allowed B)
  · intro w _
    have A₁:=gap_branch (Lip.sub L i) j₀ a w.1 x w.2
    have A₂:=gap_branch L i (a+1) w.1 (put j₀ x) w.2
    rw [show a+1+1=a+2 by omega] at A₂
    unfold node
    omega
  intro w W
  have K:gap a w.1 w.2 (node z i j₀) x≤0:=by
    apply gap_le
    intro y Y _
    rw [quiet_blank (Lip.sub (Lip.sub L i) j₀) Q Q' Y W]
    exact Nat.zero_le _
  rw [Nat.eq_zero_of_le_zero K,mul_zero]

def Clean (a:ℕ) (z:ℕ→ℤ) (i j:F):Prop :=
  ∀r:F,r≠0→∀x:ℕ,cross (a+1) 1 r z i (put j x)=0

theorem inside (L:Lip 3 z) (P₁:¬Active (root 3 z)) (U:Clean (a+1) z i j₀)
    (Q:Quiet 3 (a+1) (node z i j₀))
    (Q':Quiet 3 (a+1) (Torus.Tree.cut 3 (a+1) (node z i j₀))) (X:x<3^(a+1)):
    (∑w∈basic,load (a+3) w.1 w.2 z (put i (put j₀ x)))≤2*3^(a+2):=by
  have R:∀w∈basic,cross (a+2) w.1 w.2 z i (put j₀ x)=0:=by
    intro w W
    simp only [basic,mem_insert,mem_singleton] at W
    rcases W with rfl|rfl|rfl|rfl
    · exact first_blank L P₁ (by decide) _ _ _
    · exact first_blank L P₁ (by decide) _ _ _
    · exact U _ (by decide) _
    exact U _ (by decide) _
  have K:=Nat.mul_le_mul_left 3 (basic_bound (Lip.sub L i) j₀ a x)
  rw [pow_succ' _ (a+1),mul_left_comm 2 3]
  apply le_trans _ K
  rw [mul_sum]
  apply sum_le_sum
  intro w W
  rw [load_step L,R w W,load_step (Lip.sub L i),quiet_blank (Lip.sub (Lip.sub L i) j₀) Q Q' X W]
  simp

end Torus.Pencil.Arbor.Depth.Spill
