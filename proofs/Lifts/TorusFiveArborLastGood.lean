import TorusFiveArborLastThird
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

open Torus.Pencil.Arbor.Depth

def Good (p m t:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop :=
  ∃α β:ZMod p,β≠α ∧ (p:ℤ)^(m+(t+1))∣z (slot p m x β)-z (slot p m x α)

omit [Fact p.Prime] in
theorem asTogether (K:Prefix p (m+1) t z):Together p t z (range (p^(m+1))) :=
  fun _ X _ Y=>K _ (mem_range.mp X) _ (mem_range.mp Y)

theorem Good.start (H:Feasible p (m+1) n z) (O:2<p) (X:x<p^m):Good p m 0 z x:=by
  obtain ⟨α,β,N,T⟩:=repeats H O X
  exact ⟨α,β,N,equal_tint (H.lip (slot_exact N).1) T⟩

theorem Good.deep (X:x<p^m) (A:Good p m t z x):∃α:ZMod p,DeepPair p m t z (slot p m x α):=by
  obtain ⟨α,β,N,V⟩:=A
  exact ⟨α,_,slot_lt X β,slot_exact N,(pow_dvd_pow _ (by omega:m+t≤m+(t+1))).trans V⟩

omit [Fact p.Prime] in
theorem slot_put (m x:ℕ) (ξ α:ZMod p):
    slot p (m+1) (put ξ x) α=put ξ (slot p m x α):=by
  simp only [slot,put,pow_succ];ring

omit [Fact p.Prime] in
theorem paint_put (m x:ℕ) (ξ α:ZMod p):
    paint p (m+1) z (put ξ x) α=paint p m (child z ξ) x α:=by
  simp only [paint,tint,child,slot_put]
  rw [Int.ediv_ediv_of_nonneg (by positivity),←pow_succ']

theorem Good.up (L:Lip p z) (A:Good p m t (child z ξ) x):Good p (m+1) t z (put ξ x):=by
  obtain ⟨α,β,N,V⟩:=A
  refine ⟨α,β,N,?_⟩
  rw [slot_put,slot_put,dy L,show m+1+(t+1)=m+(t+1)+1 by omega,pow_succ']
  exact mul_dvd_mul_left _ V

theorem Good.step (H:Feasible p (m+1) n z) (X:x<p^m) (K:Prefix p (m+1) m z)
    (M:0<m) (A:Good p m (m-1) z x) (B:¬Missing m 0 (paint p m z) x):
    Good p m m z x:=by
  obtain ⟨α,β,N,V⟩:=A
  rw [Nat.sub_add_cancel M] at V
  have E:=slot_exact (m:=m) (x:=x) N
  obtain ⟨a,Q⟩:=V
  let r:ZMod p:=(a:ZMod p)/(β-α)
  by_cases R:r=0
  · have Z:(a:ZMod p)=0:=(div_eq_zero_iff.mp R).resolve_right (sub_ne_zero.mpr N)
    refine ⟨α,β,N,?_⟩
    rw [Q,←Nat.add_assoc,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp Z)
  have F:Full p m m z r (slot p m x α) (slot p m x β):=by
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
    rw [matchAt,Q,W,show m+1+m=m+m+1 by omega,pow_succ,
      show (p:ℤ)^m*r.val*(p^m*w)=p^(m+m)*(r.val*w) by rw [pow_add];ring]
    exact T.mul_left'
  exact (B (by simpa using missing H (asTogether K) X (slot_lt X β) F R M le_rfl)).elim

end Last

end Torus.Chain.Canopy
