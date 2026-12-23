import TorusFiveArborBranchRayValeSize
import TorusFiveArborChordBoth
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


def Strong (a d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (i A:F):Prop:=
  ∀x<3^(a+1),f (put i x)=A → ∀y<3^(a+1),f (put i y)=A →
    (3:ℤ)^a∣(y:ℤ)-x → (3:ℤ)^(a+1+d)∣z (put i y)-z (put i x)

theorem Strong.pair (G:Strong a d z f i A) (X:Mark a (f ∘ put i) A 1 x) (q:ℕ):
    ∃y<3^(a+1),y≠x ∧ (3:ℤ)^(a+1)∣(put i y:ℤ)-put i x ∧
      Chord.Near (a+1) d q z (put i x) (put i y):=by
  obtain ⟨y,Y,U,J,K⟩:=X.2.2 rfl
  have V:(3:ℤ)^(a+1)∣(put i y:ℤ)-put i x:=by rw [pow_succ',dx];exact mul_dvd_mul_left _ K
  exact ⟨y,Y,J,V,Chord.Near.of_shared V (G x X.1 X.2.1 y Y U K)⟩

theorem packed (H:Feasible 3 (a+2) n z) (P:Strong a d z f i A) (Q:Strong a d z f l B)
    (J:i≠h) (K:l≠h) (R:(q:F)≠0)
    (X:Mark a (f ∘ put i) A 1 x) (Y:Mark a (f ∘ put l) B 1 y) (T:t<3^(a+1))
    (V:Chord.Near (a+1) d q z (put h t) (put i x))
    (W:Chord.Near (a+1) d q z (put h t) (put l y)):
    (3:ℤ)^(a+1)∣(put l y:ℤ)-put i x:=by
  by_contra I
  obtain ⟨b,B₁,Z,D₁,E₁⟩:=P.pair X q
  obtain ⟨c,C₁,M₁,D₂,E₂⟩:=Q.pair Y q
  let L₁:Finset ℕ:={put i x,put i b,put l y,put l c}
  have E:L₁.card≤3:=by
    apply Chord.slots (U:=L₁) (d:=d) H (put_lt h T) R
    intro w W₁
    simp only [L₁,mem_insert,mem_singleton] at W₁
    rcases W₁ with rfl|rfl|rfl|rfl
    · exact ⟨put_lt i X.1,exact_edge J _ _,V⟩
    · exact ⟨put_lt i B₁,exact_edge J _ _,V.follow E₁⟩
    · exact ⟨put_lt l Y.1,exact_edge K _ _,W⟩
    exact ⟨put_lt l C₁,exact_edge K _ _,W.follow E₂⟩
  have A₁:put i x≠put i b:=fun D=>Z (put_injective i D.symm)
  have D:put l y≠put l c:=fun L=>M₁ (put_injective l L.symm)
  have A₂:put i x≠put l y:=by intro L;apply I;rw [L];simp
  have A₃:put i x≠put l c:=by intro L;apply I;rw [L,←neg_sub,dvd_neg];exact D₂
  have A₄:put i b≠put l y:=by intro L;apply I;rw [←L];exact D₁
  have A₅:put i b≠put l c:=by
    intro L
    rw [←L] at D₂
    exact I (by simpa only [sub_sub_sub_cancel_left] using dvd_sub D₁ D₂)
  simp [L₁,A₁,A₂,A₃,A₄,A₅,D] at E

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
