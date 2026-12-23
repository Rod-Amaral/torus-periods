import TorusFiveArborStreamTable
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

theorem Data.occupied (D:Data z α β) (i u:F):
    0<chart α β i u ↔ ∃j:F,Trio.color z i j=u:=by
  rw [←D.tally,Trio.freq,←card_filter,card_pos]
  simp [Finset.Nonempty]

theorem Data.active (D:Data z α β) (S:divided α β) (i:F):
    Active (root 3 (child z i)):=by
  have P:0<chart α β i (α i):=by simp [chart,count]
  obtain ⟨j,J⟩:=(D.occupied i (α i)).mp P
  have L:¬∀k:F,Trio.color z i k=α i:=fun W=>S.1 i ((D.equal i).mpr W)
  obtain ⟨k,K⟩:=not_forall.mp L
  exact ⟨k,j,fun U=>K (U.trans J)⟩

theorem Data.crossing (D:Data z α β) (L:Lip 3 z) (P₁:¬Active (root 3 z))
    (O:0<chart α β i u) (r:F):
    ∃j:F,Trio.color z i j=u ∧ cross 1 1 r z i j.val=beam (chart α β) i u r:=by
  obtain ⟨j,J⟩:=(D.occupied i u).mp O
  exact ⟨j,J,by rw [D.charge L P₁,J]⟩

theorem initial_bound (H:Feasible 3 (a+2) n z) (P₁:¬Active (root 3 z)) (R:r≠0)
    (i j:F):cross 1 1 r z i j.val*3^a≤load (a+2) 1 r z (put i (put j 0)) ∧
    cross 1 1 r z i j.val≤3:=by
  have X:put i (put j 0)<3^(a+2):=put_lt i (put_lt j (by positivity:0<3^a))
  have U:=load_any (d:=1) H.free X R
  rw [load_step H.lip,scale_cross H.lip P₁,pow_succ'] at U
  rw [load_step H.lip,scale_cross H.lip P₁]
  exact ⟨Nat.le_add_right _ _,Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans U)
    (by positivity)⟩

def Loose (a:ℕ) (z:ℕ→ℤ) (r:F):Prop :=
  ∀x<3^(a+1),load (a+1) 1 r z x<3^a

theorem Loose.low (W:Loose (a+1) z r) (L:Lip 3 z) (P₁:¬Active (root 3 z))
    (i j:F):cross 1 1 r z i j.val≤2:=by
  have U:=W _ (put_lt i (put_lt j (by positivity:0<3^a)))
  rw [load_step L,scale_cross L P₁,pow_succ'] at U
  exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right
    ((Nat.le_add_right _ _).trans_lt U) (by omega:0≤3^a))

theorem Data.cases (D:Data z α β) (H:Feasible 3 (a+2) n z)
    (P₁:¬Active (root 3 z)) (R:r≠0) (W:Loose (a+1) z r):
    (∀i:F,α i=α 0 ∧ α i=β i) ∨ divided α β:=by
  apply either
  rcases Trio.cases3 r with U|U|U
  · contradiction
  · subst r
    left
    intro i u O
    obtain ⟨j,_,J⟩:=D.crossing H.lip P₁ O 1
    obtain ⟨k,_,K⟩:=D.crossing H.lip P₁ O 2
    rw [←J,←K]
    exact ⟨W.low H.lip P₁ i j,(initial_bound H P₁ (by decide) i k).2⟩
  subst r
  right
  intro i u O
  obtain ⟨j,_,J⟩:=D.crossing H.lip P₁ O 1
  obtain ⟨k,_,K⟩:=D.crossing H.lip P₁ O 2
  rw [←J,←K]
  exact ⟨(initial_bound H P₁ one_ne_zero i j).2,W.low H.lip P₁ i k⟩

end Torus.Pencil.Arbor.Depth.Stream
