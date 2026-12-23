import TorusFiveArborBranchRayFernOpen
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
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}


def Fit (a d:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):Prop:=
  ∀x<3^(a+1),f x=A → ∀y<3^(a+1),f y=A →
    (3:ℤ)^a∣(y:ℤ)-x → (3:ℤ)^(a+d)∣z y-z x

theorem Fit.strong (G:Fit a d (child z i) (f ∘ put i) A) (H:Lip 3 z):Strong a d z f i A:=by
  intro x X C y Y D K
  rw [dy H,show a+1+d=a+d+1 by omega,pow_succ']
  exact mul_dvd_mul_left _ (G x X C y Y D K)

theorem Fit.raise (G:Fit a d z f A)
    (Q:∀r:F,r≠0 → ∀x<3^(a+1),f x=A → Torus.Tree.load (a+1) d r z x<3^a):
    Fit a (d+1) z f A:=by
  intro x X C y Y D K
  by_cases P:(3:ℤ)^(a+1)∣(y:ℤ)-x
  · have E:x≡y [MOD 3^(a+1)]:=by rw [Nat.modEq_iff_dvd,Nat.cast_pow];exact P
    change x%3^(a+1)=y%3^(a+1) at E
    rw [Nat.mod_eq_of_lt X,Nat.mod_eq_of_lt Y] at E
    rw [E,sub_self];simp
  by_contra Z
  rw [show a+(d+1)=a+1+d by omega] at Z
  have B₁:Exact 3 a ((y:ℤ)-x):=⟨K,P⟩
  obtain ⟨r,R,W⟩:=Pure.sign B₁ (G x X C y Y D K) Z
  exact (Q r R x X C).not_ge (Pure.point_cost (by omega) Y B₁ W)

theorem Fit.join (H:Lip 3 z) (P:∀i:F,Fit a d (child z i) (f ∘ put i) A):Fit (a+1) d z f A:=by
  intro x X C y Y D K
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨l,v,V,rfl⟩:=breakdown Y
  obtain rfl:=same_put K
  exact (P _).strong H _ U C _ V D (one_less K)

theorem fit_zero (M:Quorum.Model a f D₀) (Z:D₀.win A=0):Fit a d z f A:=by
  intro x X C y Y D K
  by_cases N:y=x
  · subst y;simp
  have W:=M.seen A
  obtain ⟨V,S,P,R⟩:=W
  have T:V⊆(range (3^(a+1))).filter fun x=>f x=A:=
    fun x P₀=>mem_filter.mpr ⟨mem_range.mpr (P x P₀).1,(P x P₀).2.1⟩
  have V₁:(range (3^(a+1))).filter (fun x=>f x=A)=V:=by
    apply Eq.symm
    apply eq_of_subset_of_card_le T
    change groupSize 3 (a+1) f A≤V.card
    rw [M.count,Z,S,zero_add]
  have X₁:x∈V:=by rw [←V₁];exact mem_filter.mpr ⟨mem_range.mpr X,C⟩
  have Y₁:y∈V:=by rw [←V₁];exact mem_filter.mpr ⟨mem_range.mpr Y,D⟩
  exact (N (R _ X₁ _ Y₁ K)).elim

end Torus.Pencil.Arbor.Depth.BranchRay.Fern
