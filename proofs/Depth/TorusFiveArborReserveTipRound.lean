import TorusFiveArborReserveTipGrant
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

def TipRound (z:ℕ→ℤ) (i j h:F) (x:ℕ) : Prop :=
  (∀r:F,r≠0→ outside 3 r z i j h x=0 ∧ outside 4 r z i j h x≤81) ∧
  (243-outside 4 1 z i j h x)/27+(243-outside 4 2 z i j h x)/27≤14

def Front (b:ℕ):Prop :=
  ∀{V:ℕ→ℤ} {C:Policy 3},Feasible 3 3 (b+4) V → Account 3 3 b 2 V C →
    ¬Quiet 3 3 V → Prefix 3 3 2 V ∧ 6≤C 0 1 1 ∧ 6≤C 0 1 2 ∧ C 0 1 1+C 0 1 2≤14

def NoSeven:Prop :=
  ∀{V:ℕ→ℤ} {C:Policy 3},Feasible 3 3 7 V → Account 3 3 3 2 V C → False

theorem rounded {V:ℕ→ℤ} (H:Feasible 3 6 14 z) (N:Normal 3 (tip z i l o) V)
    (F₁:Front 4) (U:Feasible 3 3 8 V) (E:Account 3 3 4 2 V (grant z V i l o))
    (Q:¬Quiet 3 3 V) (X:x<27):
    TipRound z i l o x ∧ ∀y<27,(3:ℤ)^4∣tip z i l o y-tip z i l o x:=by
  obtain ⟨P,L,M,D⟩:=F₁ U E Q
  have K:Prefix 3 3 1 V:=fun a J b W=>(pow_dvd_pow _ (by decide:1≤2)).trans (P a J b W)
  have J:=K 0 (by decide) x X
  rw [E.local_eq J,grant_at H.lip N X] at L M
  rw [E.local_eq J,E.local_eq J,grant_at H.lip N X,grant_at H.lip N X] at D
  norm_num only at L M
  refine ⟨⟨?_,D⟩,?_⟩
  · intro r R
    refine ⟨hit (d:=0) H N (fun _ T=>full_sign U Q T) (by intro a _ b _;simp) X r R,?_⟩
    rcases Trio.cases3 r with Z|Z|Z
    · contradiction
    · subst r;omega
    subst r;omega
  intro y Y
  rw [N.diff X Y,show (3:ℤ)^4=3^3*3^1 by decide]
  exact mul_dvd_mul_left _ (K _ X _ Y)

end Torus.Pencil.Arbor.Depth.Tip
