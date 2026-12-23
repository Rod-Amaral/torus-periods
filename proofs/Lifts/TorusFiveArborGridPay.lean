import TorusFiveArborGridHoles
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

def payment (m:ℕ) (z:ℕ→ℤ) (x y:ℕ):ℕ:=
  ∑r:ZMod 3,wt (m+2) (m+1) r ((y:ℤ)-x) (z y-z x)

theorem due (E:Exact 3 j ((y:ℤ)-x)) (J:j<m+2)
    (V:(3:ℤ)^(j+(m+1))∣z y-z x):3^j≤payment m z x y:=by
  obtain ⟨u,Q⟩:=E.1
  have P:(u:ZMod 3)≠0:=by
    intro N
    apply E.2
    rw [Q,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd u 3).mp N)
  let r:ZMod 3:=(tint 3 (j+(m+1)) z y-tint 3 (j+(m+1)) z x)/u
  have T:matchAt 3 (m+1) j r ((y:ℤ)-x) (z y-z x):=
    tint_match (p:=3) V Q (div_mul_cancel₀ _ P).symm
  unfold payment
  apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ r))
  rw [wt_exact r _ J E,ite_eq_left T]

theorem Board.outer (H:Board m z) (X:x<3^(m+1)) (U:u<3^(m+1)) (N:J≠I):
    1≤payment m z (put I x) (put J u):=by
  have E:=(Shift.put_diff I J x u).exact (sub_ne_zero.mpr N)
  exact due E (by omega) (by rw [zero_add];exact H.flat _ (put_lt I X) _ (put_lt J U))

theorem Board.inner (H:Board m z) (X:x<3^(m+1)) (U:u<3^(m+1))
    (D:(u:ZMod 3)≠x) (E:color m z (put I u)=color m z (put I x)):
    3≤payment m z (put I x) (put I u):=by
  have A:Shift 3 0 x u ((u:ZMod 3)-x):=⟨(u:ℤ)-x,by simp,by simp⟩
  apply due ((A.put_same I).exact (sub_ne_zero.mpr D)) (by omega)
  rw [add_comm 1]
  exact equal_tint (H.flat _ (put_lt I X) _ (put_lt I U)) E

theorem Board.capacity (H:Board m z) (X:x<3^(m+2)):
    ∑u∈range (3^(m+2)),payment m z x u≤3*3^(m+1):=by
  unfold payment
  rw [sum_comm]
  have B (r:ZMod 3):load (m+1+1) (m+1) r z x≤3^(m+1):=
    top_limit H.good.free (by omega) X r
  simpa only [load, Nat.add_assoc,sum_const,card_univ,ZMod.card,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun r _=>B r)

end Grid

end Three

end Last

end Torus.Chain.Canopy
