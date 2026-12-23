import TorusFiveArborReserveTipLaw
namespace Torus.Pencil.Arbor.Depth.Tip
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}
open Torus.Pencil.Arbor.Depth.Lens
open Torus.Pencil.Arbor.Depth.Reserve
variable {o h₀ j₀:ZMod 3}

variable {V:ℕ→ℤ}
structure Normal (k:ℕ) (z V:ℕ→ℤ) : Prop where
  diff : ∀{x y:ℕ},x<27→y<27→z y-z x=3^k*(V y-V x)
  shift : ∀{x:ℕ},x<27→∀d r,load 3 (d+k) r z x=load 3 d (r:F) V x

theorem normalize (H:Feasible 3 3 (n+k) z) (D:Deep 3 0 3 k z):
    ∃ V, Feasible 3 3 n V ∧ Normal k z V:=by
  induction k generalizing z with
  | zero=>exact ⟨_,H,by constructor <;> simp⟩
  | succ k ih=>
    have q:Quiet 3 3 z:=(deep_one (m:=2) H.lip).mp (more D)
    have E:Deep 3 0 3 k (Torus.Tree.cut 3 3 z):=by
      intro x X y Y j J B
      have W:=D x X y Y j J B
      rw [cut_diff H.lip q X Y,← Nat.add_assoc,pow_succ'] at W
      exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp W
    obtain ⟨V,G,N⟩:=ih (H.cut q) E
    refine ⟨V,G,⟨?_,?_⟩⟩
    · intro x y X Y
      rw [cut_diff H.lip q X Y,N.diff X Y,pow_succ',mul_assoc]
      rfl
    intro x X d r
    rw [← Nat.add_assoc,shift_load H.lip q _ _ X,N.shift X]

theorem tip_normal (H:Feasible 3 3 11 z) (K:Gain 3 3 z f A) (S:Solid 3 3 f A):
    ∃ V, Feasible 3 3 8 V ∧ Normal 3 z V:=by
  apply normalize (n:=8) H
  intro x X y Y j _ B
  by_cases J:j<3
  · exact Lens.through H.lip K X Y (S x X) (S y Y) J B
  have E:x=y:=(Digits.mod_nat.mp ((pow_dvd_pow _ (by omega:3≤j)).trans B)).eq_of_lt_of_lt X Y
  simp [E]

end Torus.Pencil.Arbor.Depth.Tip
