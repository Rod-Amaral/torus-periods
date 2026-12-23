import TorusFiveArborQuorumScale
namespace Torus.Pencil.Arbor.Depth.Quorum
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
open Torus.Pencil.Arbor.Depth.Wave Torus.Pencil.Arbor.Depth.Trail
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay
open Torus.Pencil.Arbor.Depth.Duet
variable {N H₀:ℕ} {a₁ a₂ j₀:ZMod 3} {δ:F→F}
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {c:ℕ}
variable {L:F→Poll} {D:Poll}

def Mark (a:ℕ) (f:ℕ→F) (u:F) (s x:ℕ):Prop:=
  x<3^(a+1) ∧ f x=u ∧ (s=1 → ∃y<3^(a+1),f y=u ∧ y≠x ∧ (3:ℤ)^a∣(y:ℤ)-x)

def Pack (a:ℕ) (f:ℕ→F) (u:F) (s q:ℕ):Prop:=
  ∃U:Finset ℕ,U.card=q ∧ (∀x∈U,Mark a f u s x) ∧
    ∀x∈U,∀y∈U,(3:ℤ)^a∣(y:ℤ)-x→y=x

structure Model (a:ℕ) (f:ℕ→F) (D:Poll):Prop where
  scale:Scale (3^a) D
  win:∀u:F,Pack a f u 1 (D.win u)
  seen:∀u:F,Pack a f u 0 (D.seen u)
  count:∀u:F,groupSize 3 (a+1) f u=D.win u+D.seen u

theorem same_put (X:(3:ℤ)^(a+1)∣(put l y:ℤ)-put i x):l=i:=by
  have K:(3:ℤ)∣(put l y:ℤ)-put i x:=dvd_trans (dvd_pow_self _ (by omega:a+1≠0)) X
  have H:((put l y:ℤ):F)=((put i x:ℤ):F):=(ZMod.intCast_eq_intCast_iff _ _ 3).mpr
    (by rw [Int.modEq_iff_dvd];rw [←neg_sub];exact dvd_neg.mpr K)
  simpa only [Int.cast_natCast,put_cast] using H

theorem one_less (X:(3:ℤ)^(a+1)∣(put i y:ℤ)-put i x):(3:ℤ)^a∣(y:ℤ)-x:=by
  rw [dx,pow_succ'] at X
  exact (mul_dvd_mul_iff_left (by decide:(3:ℤ)≠0)).mp X

theorem Mark.lift (M:Mark a (f ∘ put i) u s x):Mark (a+1) f u s (put i x):=by
  obtain ⟨X,V,J⟩:=M
  refine ⟨put_lt i X,V,fun E=>?_⟩
  obtain ⟨y,Y,U,Q,B⟩:=J E
  refine ⟨_,put_lt i Y,U,fun R=>Q (put_injective i R),?_⟩
  rw [dx,pow_succ']
  exact mul_dvd_mul_left _ B

theorem Pack.point (G:Pack a f u s q) (H:0<q):∃x,Mark a f u s x:=by
  obtain ⟨U,rfl,X,_⟩:=G
  obtain ⟨x,J⟩:=card_pos.mp H
  exact ⟨x,X x J⟩

end Torus.Pencil.Arbor.Depth.Quorum
