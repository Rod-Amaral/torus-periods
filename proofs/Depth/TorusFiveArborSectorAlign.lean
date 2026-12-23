import TorusFiveArborSectorUniform
namespace Torus.Pencil.Arbor.Depth.Sector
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

def Dense (m:ℕ) (f:ℕ→F) (A:F):Prop:=
  ∀i:F,∀x<3^m,f (put i x)=A→3^m<2*groupSize 3 m (f ∘ put i) A

theorem solid (T:Tint 3 (m+1) 0 z f) (H:Lip 3 z)
    (X:x<3^m) (C:f (put i x)=A):groupSize 3 m (f ∘ put i) A=3^m:=by
  unfold groupSize
  rw [filter_eq_self.mpr,card_range]
  intro y Y
  change f (put i y)=A
  rw [←C]
  apply (T.diff (put_lt i (mem_range.mp Y)) (put_lt i X)).mpr
  rw [dy H,pow_one]
  exact dvd_mul_right _ _

theorem dense (G:Uniform k A t f) (T:Tint 3 (k+t+1) t z f)
    (H:Lip 3 z):Dense (k+t) f A:=by
  intro i x X C
  cases t with
  | zero=>
    rw [add_zero,solid T H X C]
    have :=Nat.pow_pos (by decide:0<3) (n:=k)
    omega
  | succ t=>
    rw [←add_assoc k t 1,(G.down i).count,pow_succ' 3 (k+t)]
    have :=Nat.pow_pos (by decide:0<3) (n:=k+t)
    omega

theorem assemble (M:Shield 3 (m+1) t D z f A) (H:Lip 3 z)
    (T:Tint 3 (m+1) t z f) (G:Dense m f A)
    (Z:∀l:F,PartialPrefix 3 m D (child z l) (f ∘ put l) A) (K:t<D):
    PartialPrefix 3 (m+1) D z f A:=by
  suffices E:∀d:ℕ,t+1≤d→d≤D→PartialPrefix 3 (m+1) d z f A from E D K le_rfl
  intro d R
  induction d,R using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d R ih=>
    intro W x X C y Y E
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    obtain ⟨l,v,V,rfl⟩:=breakdown Y
    apply together M H Z (ih (by omega)) _ R W U V C E
    have :=G i _ U C
    have :=G l _ V E
    omega
end Torus.Pencil.Arbor.Depth.Sector
