import TorusFiveArborBranchRayFernModel
namespace Torus.Pencil.Arbor.Depth.BranchRay.Thicket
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
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern


def Field (a d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A r:F):Prop:=
  ∀j:ℕ,j<a → ∀U:Finset ℕ,(∀x∈U,Mark a f A 1 x) →
    (∀x∈U,∀y∈U,(3:ℤ)^a∣(y:ℤ)-x → y=x) →
    (∀x∈U,∀y∈U,(3:ℤ)^j∣(y:ℤ)-x ∧ matchAt 3 d j r ((y:ℤ)-x) (z y-z x)) →
    U.card≤3^(a-(j+1))

theorem Field.down (G:Field (a+1) d z f A r) (H:Lip 3 z) (i:F):
    Field a d (child z i) (f ∘ put i) A r:=by
  intro j J U P L D
  rw [←card_image_of_injective U (put_injective i),show a-(j+1)=a+1-(j+1+1) by omega]
  apply G (j+1) (by omega)
  · intro x X
    obtain ⟨y,Y,rfl⟩:=mem_image.mp X
    exact (P _ Y).lift
  · intro x X y Y V
    obtain ⟨u,M,rfl⟩:=mem_image.mp X
    obtain ⟨v,N,rfl⟩:=mem_image.mp Y
    exact congrArg _ (L u M v N (one_less V))
  intro x X y Y
  obtain ⟨u,M,rfl⟩:=mem_image.mp X
  obtain ⟨v,N,rfl⟩:=mem_image.mp Y
  exact Sector.transfer H i (D u M v N)

theorem field (H:Feasible 3 (a+2) n z) (T:Tint 3 (a+2) d z f)
    (P:Strong a d z f i A) (I:l≠i) (R:r≠0) (Y:y<3^(a+1))
    (E:A-f (put l y)=r*(i-l)):Field a d (child z i) (f ∘ put i) A r:=by
  intro j J U W L D
  by_cases K:U.Nonempty
  · obtain ⟨x,X⟩:=K
    obtain ⟨Y₁,C⟩:=Sector.aim T (I:=i) (L:=l) (W x X).1 Y (W x X).2.1 rfl E I
    have M:j+1<a+1:=by omega
    obtain ⟨t,_,_,U₁⟩:=Sector.extend Y₁ C (by omega:0<a+1)
    have Z (v:ℕ) (V:v∈U):∃q:ℕ,q<3^(a+1) ∧ (q:F)=r ∧
        partner 3 (a+1) d q z (put l y) (put i v) ∧
        fits 3 (j+1+1) d q ((put i x:ℤ)-put l y) (z (put i x)-z (put l y)):=by
      have N:=Sector.transfer H.lip i (D x X v V)
      exact Sector.exterior Y₁ C M (by omega) N.1 N.2
    choose! g F₁ using Z
    rw [show a-(j+1)=a+1-(j+1+1) by omega,←Torus.Tree.residue_size (p:=3) M t]
    apply card_le_card_of_injOn g
    · intro u W₁
      exact mem_filter.mpr ⟨mem_range.mpr (F₁ _ W₁).1,
        Sector.precise Y₁ (trim U₁ M) (F₁ _ W₁).2.2.2⟩
    intro u W₁ v V G
    have Z₁:=F₁ u W₁
    rw [G] at Z₁
    exact L v V u W₁ (P.separated H I R Y _ Z₁.2.1 _ (W _ W₁) _ (W _ V) Z₁.2.2.1.2 (F₁ _ V).2.2.1.2)
  rw [not_nonempty_iff_eq_empty.mp K,card_empty];exact Nat.zero_le _

end Torus.Pencil.Arbor.Depth.BranchRay.Thicket
