import TorusFiveArborBranchRayFrostlineLimits
namespace Torus.Pencil.Arbor.Depth.BranchRay.Frostline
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
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}

theorem absent_side {a b c v₀ v₁ v₂ w₀ w₁ w₂:ℕ}
    (Z:11≤a+b+c) (K:5≤a)
    (V:v₀+v₁+v₂≤18) (W:w₀+w₁+w₂≤18)
    (P₀:Cell a v₀ w₀) (P₁:Cell a v₁ w₁) (P₂:Cell a v₂ w₂)
    (Q₀:Cell b v₀ w₁) (Q₁:Cell b v₁ w₂) (Q₂:Cell b v₂ w₀)
    (R₀:Cell c v₀ w₂) (R₁:Cell c v₁ w₀) (R₂:Cell c v₂ w₁)
    (F₀:0<v₂) (F₁:w₂=0) (F₂:0<w₀ ∨ 0<w₁) (F₃:0<v₀+w₀) (F₄:0<v₁+w₁):
    Limits (a+b+c) a (v₀+v₁+v₂) (w₀+w₁+w₂):=by
  rcases F₂ with Y|Y
  · exact absent Z K V W P₀ P₁ P₂ Q₀ Q₁ Q₂ R₀ R₁ R₂ F₀ F₁ Y F₄
  have E:=absent (a:=a) (b:=c) (c:=b) (v₀:=v₁) (v₁:=v₀) (v₂:=v₂)
    (w₀:=w₁) (w₁:=w₀) (w₂:=w₂) (by omega) K (by omega) (by omega)
    P₁ P₀ P₂ R₁ R₀ R₂ Q₁ Q₀ Q₂ F₀ F₁ Y F₃
  rw [add_right_comm a b c,add_comm v₀ v₁,add_comm w₀ w₁]
  exact E

theorem swap {a b c:ℕ} (H:Cell a b c):Cell a c b:=by
  exact ⟨fun X=>by rw [add_comm];exact H.1 X,H.2.2,H.2.1⟩

theorem arithmetic {a b c v₀ v₁ v₂ w₀ w₁ w₂:ℕ}
    (Z:11≤a+b+c) (K:5≤a)
    (V:v₀+v₁+v₂≤18) (W:w₀+w₁+w₂≤18)
    (P₀:Cell a v₀ w₀) (P₁:Cell a v₁ w₁) (P₂:Cell a v₂ w₂)
    (Q₀:Cell b v₀ w₁) (Q₁:Cell b v₁ w₂) (Q₂:Cell b v₂ w₀)
    (R₀:Cell c v₀ w₂) (R₁:Cell c v₁ w₀) (R₂:Cell c v₂ w₁):
    Limits (a+b+c) a (v₀+v₁+v₂) (w₀+w₁+w₂):=by
  by_cases L:v₀+v₁+v₂+(w₀+w₁+w₂)≤18
  · unfold Limits;omega
  have E₀:0<v₀+w₀:=by
    have :=P₁.1 (by omega)
    have :=P₂.1 (by omega)
    omega
  have E₁:0<v₁+w₁:=by
    have :=P₀.1 (by omega)
    have :=P₂.1 (by omega)
    omega
  have E₂:0<v₂+w₂:=by
    have :=P₀.1 (by omega)
    have :=P₁.1 (by omega)
    omega
  have U₁:0<v₀+v₁+v₂:=by omega
  have U₂:0<w₀+w₁+w₂:=by omega
  by_cases Y:w₂=0
  · have E:=absent_side (a:=a) (b:=b) (c:=c) (v₀:=v₀) (v₁:=v₁) (v₂:=v₂)
      (w₀:=w₀) (w₁:=w₁) (w₂:=w₂) Z K (by omega) (by omega)
      P₀ P₁ P₂
      Q₀ Q₁ Q₂
      R₀ R₁ R₂
      (by omega) Y (by omega) (by omega) (by omega)
    unfold Limits at E ⊢
    omega
  by_cases Y:w₀=0
  · have E:=absent_side (a:=a) (b:=b) (c:=c) (v₀:=v₁) (v₁:=v₂) (v₂:=v₀)
      (w₀:=w₁) (w₁:=w₂) (w₂:=w₀) Z K (by omega) (by omega)
      P₁ P₂ P₀
      Q₁ Q₂ Q₀
      R₁ R₂ R₀
      (by omega) Y (by omega) (by omega) (by omega)
    unfold Limits at E ⊢
    omega
  by_cases Y:w₁=0
  · have E:=absent_side (a:=a) (b:=b) (c:=c) (v₀:=v₂) (v₁:=v₀) (v₂:=v₁)
      (w₀:=w₂) (w₁:=w₀) (w₂:=w₁) Z K (by omega) (by omega)
      P₂ P₀ P₁
      Q₂ Q₀ Q₁
      R₂ R₀ R₁
      (by omega) Y (by omega) (by omega) (by omega)
    unfold Limits at E ⊢
    omega
  by_cases Y:v₂=0
  · have E:=absent_side (a:=a) (b:=c) (c:=b) (v₀:=w₀) (v₁:=w₁) (v₂:=w₂)
      (w₀:=v₀) (w₁:=v₁) (w₂:=v₂) (by omega) K (by omega) (by omega)
      (swap P₀) (swap P₁) (swap P₂)
      (swap R₁) (swap R₂) (swap R₀)
      (swap Q₂) (swap Q₀) (swap Q₁)
      (by omega) Y (by omega) (by omega) (by omega)
    unfold Limits at E ⊢
    omega
  by_cases Y:v₀=0
  · have E:=absent_side (a:=a) (b:=c) (c:=b) (v₀:=w₁) (v₁:=w₂) (v₂:=w₀)
      (w₀:=v₁) (w₁:=v₂) (w₂:=v₀) (by omega) K (by omega) (by omega)
      (swap P₁) (swap P₂) (swap P₀)
      (swap R₂) (swap R₀) (swap R₁)
      (swap Q₀) (swap Q₁) (swap Q₂)
      (by omega) Y (by omega) (by omega) (by omega)
    unfold Limits at E ⊢
    omega
  by_cases Y:v₁=0
  · have E:=absent_side (a:=a) (b:=c) (c:=b) (v₀:=w₂) (v₁:=w₀) (v₂:=w₁)
      (w₀:=v₂) (w₁:=v₀) (w₂:=v₁) (by omega) K (by omega) (by omega)
      (swap P₂) (swap P₀) (swap P₁)
      (swap R₀) (swap R₁) (swap R₂)
      (swap Q₁) (swap Q₂) (swap Q₀)
      (by omega) Y (by omega) (by omega) (by omega)
    unfold Limits at E ⊢
    omega
  have H (v w:ℕ) (D:Cell a v w) (F₁:v≠0) (G:w≠0):a+w≤9 ∧ a+v≤9:=
    ⟨D.2.1 (Nat.pos_of_ne_zero F₁),D.2.2 (Nat.pos_of_ne_zero G)⟩
  have :=H _ _ P₀ (by assumption) (by assumption)
  have :=H _ _ P₁ (by assumption) (by assumption)
  have :=H _ _ P₂ (by assumption) (by assumption)
  unfold Limits
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Frostline
