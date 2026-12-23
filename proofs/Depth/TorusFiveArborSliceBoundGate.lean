import TorusFiveArborDensityAll
namespace Torus.Pencil.Arbor.Depth.SliceBound
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ A B : ZMod p}
variable {f : ℕ → ZMod p}
local notation "F" => ZMod p
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.Density
variable {c t₀:ℤ}

def mark (z:ℕ→ℤ) (d:ℕ) (ρ:F) (c:ℤ) (x:ℕ):F:=
  if z x≡c+(p:ℤ)^d*ρ.val*x [ZMOD (p:ℤ)^(d+1)] then 0 else 1

theorem marked : mark z d ρ c x=0 ↔
    z x≡c+(p:ℤ)^d*ρ.val*x [ZMOD (p:ℤ)^(d+1)]:=by
  simp [mark]

theorem same (X:mark z d ρ c x=0) (Y:mark z d ρ c y=0):
    matchAt p d 0 ρ ((y:ℤ)-x) (z y-z x):=by
  unfold matchAt
  have K:=(marked.mp Y).sub (marked.mp X)
  rw [add_sub_add_left_eq_sub,←mul_sub] at K
  rw [show 0+1+d=d+1 by omega]
  exact K

theorem shift (i:F) (x y:ℕ):
    c+(p:ℤ)^d*ρ.val*(put i x)≡c+(p:ℤ)^d*ρ.val*(put i y) [ZMOD (p:ℤ)^(d+1)]:=by
  rw [Int.modEq_iff_dvd,add_sub_add_left_eq_sub,←mul_sub,dx,pow_succ]
  exact ⟨(ρ.val:ℤ)*((y:ℤ)-x),by ring⟩

theorem share (L:Lip p z) (i ρ:F) (c:ℤ) (a d:ℕ):
    PartialPrefix p a d (child z i) (mark z d ρ c ∘ put i) 0:=by
  intro x _ C y _ D
  have E:=(marked.mp C).trans ((shift i x y).trans (marked.mp D).symm)
  rw [Int.modEq_iff_dvd,dy L,pow_succ'] at E
  exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp E

theorem closed (V:DecidedBy p (a+1) (b+2) (d+1) z) (i ρ:F) (c:ℤ):
    Settled p a (b+1) (mark z d ρ c ∘ put i) 0:=by
  intro x X y Y W C
  have D:=V _ (put_lt i X) _ (put_lt i Y) (by rw [dx,pow_succ'];exact mul_dvd_mul_left _ W)
  apply marked.mpr
  exact (Int.modEq_iff_dvd.mpr D).symm.trans ((marked.mp C).trans (shift i x y))

end Torus.Pencil.Arbor.Depth.SliceBound
