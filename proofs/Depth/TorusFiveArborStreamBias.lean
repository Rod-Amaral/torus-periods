import TorusFiveArborStreamModest
namespace Torus.Pencil.Arbor.Depth.Stream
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

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

theorem low_table : ∀u v w h j k:F,
    let α:=BranchRay.triple u v w
    let β:=BranchRay.triple h j k
    divided α β → ∃i r:F,r≠0 ∧ beam (chart α β) i (α i) r=1:=by decide +kernel

theorem biased (S:divided α β):∃i r:F,r≠0 ∧ beam (chart α β) i (α i) r=1:=by
  have K:=low_table (α 0) (α 1) (α 2) (β 0) (β 1) (β 2)
  rw [BranchRay.triple_eta,BranchRay.triple_eta] at K
  exact K S

theorem Data.twins (D:Data z α β) (i:F):
    ∃j k:F,k≠j ∧ Trio.color z i k=Trio.color z i j ∧ Trio.color z i j=α i:=by
  have K:1<Trio.freq z i (α i):=by
    rw [D.tally,chart,count,ite_eq_left rfl]
    omega
  rw [Trio.freq,←card_filter] at K
  obtain ⟨k,X,j,Y,N⟩:=one_lt_card.mp K
  exact ⟨j,k,N,(mem_filter.mp X).2.trans (mem_filter.mp Y).2.symm,(mem_filter.mp Y).2⟩

theorem Data.blocked (D:Data z α β) (H:Feasible 3 (a+3) n z) (P₁:¬Active (root 3 z))
    (S:divided α β) (R:r≠0) (i:F) (x:ℕ):gap (a+2) 1 r (child z i) x=0:=by
  apply Nat.eq_zero_of_le_zero
  apply gap_le
  intro y Y _
  have K:y/3<3^(a+1):=(Nat.div_lt_iff_lt_mul (by decide:0<3)).mpr (by rwa [←pow_succ])
  rw [←put_self 3 y,no_internal (H.raise_height (Nat.le_add_right n 3)) P₁ R
    (D.sizes H.lip P₁ S R i (y:F)).1.ne' (D.active S i) K]
  exact Nat.zero_le _

theorem Data.add (D:Data z α β) (H:Feasible 3 (a+3) n z) (P₁:¬Active (root 3 z))
    (S:divided α β) (R:r≠0) (B:1≤b) (i:F) (x:ℕ):
    gap (a+3) 1 r z (put i x)+3*waste 3 (a+2) b (child z i) x≤
      waste 3 (a+3) b z (put i x):=by
  have E:({(1,r)}:Finset (ℕ×F)) ⊆ Allowed 3 (b+1):=
    singleton_subset_iff.mpr (allowed_iff.mpr ⟨by omega,.inl R⟩)
  have V:=waste_add (i:=i) (x:=x) (a:=a+2) H.lip E (by
    intro w W
    rw [mem_singleton.mp W]
    exact D.blocked H P₁ S R i x)
  rwa [sum_singleton] at V

end Torus.Pencil.Arbor.Depth.Stream
