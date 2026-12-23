import TorusFiveArborWaveBound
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

def count (u v w:F):ℕ:=(if w=u then 2 else 0)+(if w=v then 1 else 0)

def chart (α β:F→F):Map':=fun i=>count (α i) (β i)

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem data_table : ∀u v w:F,
    let g:=BranchRay.triple u v w
    (∀j k:F,g j=g k→j=k) ∨ ∃h l:F,
      (∀t:F, (∑j:F,if g j=t then 1 else (0:ℕ))=count h l t) ∧
      (h=l ↔ ∀j:F,g j=h):=by decide +kernel

theorem choice (H:Feasible 3 (a+2) (n+1) z) (i:F):
    ∃h l:F,(∀u:F,Trio.freq z i u=count h l u) ∧
      (h=l ↔ ∀j:F,Trio.color z i j=h):=by
  obtain ⟨j,l,N,D⟩:=(H.restrict i).duplicate (by decide)
  have R:=data_table (Trio.color z i 0) (Trio.color z i 1) (Trio.color z i 2)
  rw [BranchRay.triple_eta] at R
  exact R.resolve_left (fun U=>N (U l j D))

structure Data (z:ℕ→ℤ) (α β:F→F):Prop where
  tally:∀i u:F,Trio.freq z i u=chart α β i u
  equal:∀i:F,α i=β i ↔ ∀j:F,Trio.color z i j=α i

theorem data_of (H:Feasible 3 (a+2) (n+1) z):∃α β:F→F,Data z α β:=by
  choose α β T E using choice H
  exact ⟨α,β,T,E⟩

theorem Data.charge (D:Data z α β) (L:Lip 3 z) (P₁:¬Active (root 3 z))
    (i j r:F):cross 1 1 r z i j.val=beam (chart α β) i (Trio.color z i j) r:=by
  rw [Trio.hits (l:=i+1) (s:=i-1) L P₁ (by simp) (by simp)
    ((show ∀x:F,x-1≠x+1 by decide) i),D.tally,D.tally]
  unfold beam
  rw [show i+1-i=1 by ring,show i-1-i=-1 by ring,mul_one,mul_neg_one,←sub_eq_add_neg]

end Torus.Pencil.Arbor.Depth.Stream
