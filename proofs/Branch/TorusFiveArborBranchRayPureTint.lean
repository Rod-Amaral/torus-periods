import TorusFiveArborBranchRayGroupClass
namespace Torus.Pencil.Arbor.Depth.BranchRay.Pure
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
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}

def pos (i l r:F):ℕ:=put i (put l r.val)

theorem pos_lt (i l r:F):pos i l r<3^3:=put_lt i (put_lt l (ZMod.val_lt r))

theorem pos_ne (N:l≠i):¬(3:ℤ)∣(pos l h o:ℤ)-pos i e r:=by
  rw [←show ((3:ℕ):ℤ)=3 by rfl,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  simpa [pos,put_cast,eq_comm] using N

theorem pos_add (i l r:F):(pos i l r:ℤ)=i.val+3*(l.val+3*(r.val:ℤ)):=by
  simp [pos,put]

theorem pos_iff (i l h r e:F):(3:ℤ)^2∣(pos i l h:ℤ)-pos i r e ↔ l=r:=by
  rw [pos,pos,dx,pow_two]
  have C:((↑(3:ℕ):ℤ))=3:=rfl
  rw [C,mul_dvd_mul_iff_left (by norm_num: (3:ℤ)≠0),
    ←C,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  simp [put_cast,eq_comm]

theorem pre (G:Node 2 z f A B) (X:x<27) (C:f x=A) (Y:y<27) (J:f y=A):
    (3:ℤ)^3∣z y-z x:=(G.tint.diff X Y).mp (C.trans J.symm)

theorem g_tint (G:Node 2 z f A B) (S:Solid 3 2 (f ∘ put i) A):
    Tint 3 2 2 (child z i) (tint 3 3 z ∘ put i):=by
  intro x X y Y
  have E:=pre G (put_lt i X) (S _ X) (put_lt i Y) (S _ Y)
  obtain ⟨u,Q,R⟩:=tint_diff (p:=3) E
  have W:u ≡ (tint 3 3 z (put i y)).val - ((tint 3 3 z (put i x)).val:ℤ) [ZMOD (3:ℤ)]:=by
    rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_eq_intCast_iff]
    simpa using R
  rw [dy G.good.lip] at Q
  norm_num at Q
  have K:child z i y-child z i x=3^2*u:=by norm_num;omega
  rw [K,pow_succ]
  exact W.mul_left'

theorem equal_g (G:Node 2 z f A B) (X:x<27) (C:f x=A) (Y:y<27) (J:f y=A)
    (E:tint 3 3 z y=tint 3 3 z x):(3:ℤ)^4∣z y-z x:=
  equal_tint (pre G X C Y J) E

def dot (z:ℕ→ℤ) (i l r:F):F:=tint 3 3 z (pos i l r)

theorem z_tint (E:(3:ℤ)^t∣z y-z x) (Q:(3:ℤ)^(t+1)∣z y-z x):
    tint 3 t z y=tint 3 t z x:=by
  obtain ⟨u,P,R⟩:=tint_diff (p:=3) E
  rw [P,pow_succ] at Q
  have J:(3:ℤ)∣u:=(mul_dvd_mul_iff_left (by positivity:(3:ℤ)^t≠0)).mp Q
  rw [←show ((3:ℕ):ℤ)=3 by rfl,←ZMod.intCast_zmod_eq_zero_iff_dvd,R] at J
  exact sub_eq_zero.mp J
end Torus.Pencil.Arbor.Depth.BranchRay.Pure
