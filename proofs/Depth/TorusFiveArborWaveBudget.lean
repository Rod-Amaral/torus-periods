import TorusFiveArborWaveAtoms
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

def minimumPolicy (p a:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Policy p:=
  fun x d r=>(range (p^a)).sup (fun y=>if (p:ℤ)^d∣z y-z x then load a d r z y else 0)

theorem minimum_eq (D:(p₀:ℤ)^d∣z y-z x) (a:ℕ) (ρ:ZMod p₀):
    minimumPolicy p₀ a z x d ρ=minimumPolicy p₀ a z y d ρ:=by
  have K (w:ℕ):(p₀:ℤ)^d∣z w-z x ↔ (p₀:ℤ)^d∣z w-z y:=by
    simp only [←Int.modEq_iff_dvd] at D ⊢
    exact ⟨fun U=>D.symm.trans U,fun U=>D.trans U⟩
  simp only [minimumPolicy,K]

theorem minimum_bound (X:x<p₀^a) (d:ℕ) (ρ:ZMod p₀):
    load a d ρ z x≤minimumPolicy p₀ a z x d ρ:=by
  exact le_trans (by simp : load a d ρ z x≤
    (if (p₀:ℤ)^d∣z x-z x then load a d ρ z x else 0))
    (le_sup (s:=range (p₀^a)) (f:=fun y=>if (p₀:ℤ)^d∣z y-z x then load a d ρ z y else 0)
      (mem_range.mpr X))

theorem minimum_valid (H:Feasible p₀ (a+1) (a+1+(b+1)) z)
    (U:∀x<p₀^(a+1),waste p₀ (a+1) b z x≤k*p₀^a):
    Account p₀ (a+1) b k z (minimumPolicy p₀ (a+1) z):=by
  refine ⟨fun D=>minimum_eq D _,?_,?_⟩
  · intro x X d r W
    refine ⟨minimum_bound X _ _,?_⟩
    apply Finset.sup_le
    intro y Y
    split
    · obtain ⟨_,N⟩:=allowed_iff.mp W
      rcases N with N|N
      · exact load_any H.free (mem_range.mp Y) N
      exact top_limit H.free (by omega) (mem_range.mp Y) _
    exact Nat.zero_le _
  intro x X
  have B:=Nat.add_le_add_left (U x X) ((a+1)*(p₀-1)*p₀^a)
  rw [←total_eq H.lip a b x,waste,←sum_add_distrib,total_eq H.lip a b x,←add_mul] at B
  apply le_trans _ B
  apply sum_le_sum
  intro w _
  apply Finset.sup_le
  intro y Y
  split
  next D=>exact le_gap (mem_range.mp Y) D _
  exact Nat.zero_le _

theorem exact_budget (H:Feasible p₀ (a+1) (a+1+(b+1)) z):
    (∃U,Account p₀ (a+1) b k z U) ↔ ∀x<p₀^(a+1),waste p₀ (a+1) b z x≤k*p₀^a:=
  ⟨fun ⟨_,E⟩ _ X=>account_waste H.lip E X,fun W=>⟨_,minimum_valid H W⟩⟩

end Torus.Pencil.Arbor.Depth.Wave
