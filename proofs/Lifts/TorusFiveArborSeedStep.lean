import TorusFiveArborSeedDigit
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

open Torus.Pencil.Arbor Torus.Pencil.Arbor.Depth

namespace Digit

theorem step (H:Feasible p (m+1) n z) (X:x<p^m) (K:Prefix p (m+1) t z)
    (M:0<m) (T:0<t) (A:Good p m (t-1) z x) (B:¬Missing m 0 (ink p m t z) x):
    Good p m t z x:=by
  obtain ⟨α,β,N,V⟩:=A
  rw [Nat.sub_add_cancel (by omega:0<t)] at V
  have E:=slot_exact (m:=m) (x:=x) N
  obtain ⟨a,Q⟩:=V
  let r:ZMod p:=(a:ZMod p)/(β-α)
  by_cases R:r=0
  · have Z:(a:ZMod p)=0:=(div_eq_zero_iff.mp R).resolve_right (sub_ne_zero.mpr N)
    refine ⟨α,β,N,?_⟩
    rw [Q,←Nat.add_assoc,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp Z)
  have F:Full p m t z r (slot p m x α) (slot p m x β):=by
    obtain ⟨w,W⟩:=E.1
    have D:(w:ZMod p)=β-α:=by
      have P:(slot p m x β:ℤ)-slot p m x α=(p:ℤ)^m*(β.val-(α.val:ℤ)):=by
        simp only [slot,Nat.cast_add,Nat.cast_mul,Nat.cast_pow];ring
      have J:=mul_left_cancel₀ (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))
        (W.symm.trans P)
      simp [J]
    have T:a≡r.val*w [ZMOD (p:ℤ)]:=by
      rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,D,Int.cast_natCast,ZMod.natCast_zmod_val]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr N)).symm
    refine ⟨E,?_⟩
    rw [matchAt,Q,W,show m+1+t=m+t+1 by omega,pow_succ,
      show (p:ℤ)^t*r.val*(p^m*w)=p^(m+t)*(r.val*w) by rw [pow_add];ring]
    exact T.mul_left'
  apply False.elim
  apply B
  refine ⟨α,r,R,?_⟩
  intro y Y ξ T W γ J
  have P:=W.slots M α γ
  have D:slot p m y γ≠slot p m x β:=by
    intro I
    have V:=(P.exact T).2
    rw [I] at V
    exact V ((pow_dvd_pow _ (show 0+1≤m by omega)).trans E.1)
  apply F.alone H (slot_lt X _) (slot_lt X _) (slot_lt Y _) D (.inl R)
  apply P.meets T (by omega)
  · rw [zero_add]
    exact K _ (slot_lt X _) _ (slot_lt Y _)
  rw [zero_add]
  exact J

end Digit

end Three

end Last

end Torus.Chain.Canopy
