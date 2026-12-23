import TorusFiveArborBranchRayFernPairs
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fern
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
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000


def Separated (a d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (i l B r:F) (x j:ℕ):Prop:=
  ∀q:ℕ,(q:F)=r → ∀y:ℕ,Mark a (f ∘ put l) B j y →
    ∀t:ℕ,Mark a (f ∘ put l) B j t →
    Chord.Near (a+1) d q z (put i x) (put l y) →
    Chord.Near (a+1) d q z (put i x) (put l t) → (3:ℤ)^a∣(y:ℤ)-t

theorem Strong.separated (G:Strong a d z f l B) (H:Feasible 3 (a+2) n z)
    (I:i≠l) (R:r≠0) (X:x<3^(a+1)):Separated a d z f i l B r x 1:=by
  intro q D y Y t T V W
  exact one_less (packed H G G I.symm I.symm (D.trans_ne R) T Y X W V)

def Image (a d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (i l B r:F) (x j N:ℕ) (U:Finset ℕ):Prop:=
  U⊆Chord.rays a r ∧ U.card=N ∧ ∀q∈U,
    ∃y,Mark a (f ∘ put l) B j y ∧ Chord.Near (a+1) d q z (put i x) (put l y)

theorem project (T:Tint 3 (a+2) d z f)
    (G:Separated a d z f i l B r x j) (I:i≠l) (E:B-A=r*(l-i))
    (X:Mark a (f ∘ put i) A s x) (W:Quorum.Pack a (f ∘ put l) B j N):
    ∃U:Finset ℕ,Image a d z f i l B r x j N U:=by
  obtain ⟨U,rfl,Y,J⟩:=W
  have L (y:ℕ) (M:y∈U):∃q:ℕ,q<3^(a+1) ∧ (q:F)=r ∧
      Chord.Near (a+1) d q z (put i x) (put l y):=by
    obtain ⟨W,K⟩:=Sector.aim T (Y y M).1 X.1 (Y y M).2.1 X.2.1 E I
    exact Sector.extend W K (by omega)
  choose! g P using L
  refine ⟨U.image g,?_,?_,?_⟩
  · intro q Q
    obtain ⟨y,M,rfl⟩:=mem_image.mp Q
    exact mem_filter.mpr ⟨mem_range.mpr (P y M).1,(P y M).2.1⟩
  · apply card_image_iff.mpr
    intro y M t O D
    have B₁:=P t O
    rw [←D] at B₁
    exact J t O y M (G _ (P y M).2.1 _ (Y y M) _ (Y t O) (P y M).2.2 B₁.2.2)
  intro q Q
  obtain ⟨y,M,rfl⟩:=mem_image.mp Q
  exact ⟨y,Y y M,(P y M).2.2⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
