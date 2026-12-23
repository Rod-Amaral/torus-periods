import TorusFiveArborPeaksCount
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Peaks
open scoped Classical
variable {w v:ℕ→ℤ} {m l₀:ℕ} {g:ℕ→ℕ}

theorem scale_wt (k a d:ℕ) (s:F) (X Z:ℤ):
    wt (k+a) d s ((p:ℤ)^k*X) ((p:ℤ)^k*Z)=p^k*wt a d s X Z:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [Nat.succ_add,pow_succ',mul_assoc,mul_assoc,wt_step,ih,pow_succ',mul_assoc]

theorem scale_out (a d D:ℕ) (s:F) (X Z:ℤ):
    wt a (D+d) s X ((p:ℤ)^D*Z)=wt a d s X Z:=by
  apply sum_congr rfl
  intro i _
  have E:matchAt p (D+d) i s X ((p:ℤ)^D*Z) ↔ matchAt p d i s X Z:=by
    simp only [matchAt,show i+1+(D+d)=D+(i+1+d) by omega,pow_add _ D,mul_assoc]
    exact ⟨Int.ModEq.mul_left_cancel' (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
      fun h=>h.mul_left'⟩
  simp only [E]

def Within (p a D k:ℕ) (z w:ℕ→ℤ) (u:ℕ):Prop:=
  u<p^k ∧ ∀x<p^(a+1),∀y<p^(a+1),
     z (u+p^k*y)-z (u+p^k*x)=(p:ℤ)^(D+k)*(w y-w x)

omit [Fact p.Prime] in
theorem Within.lt (I:Within p a D k z w u) (X:x<p^(a+1)):u+p^k*x<p^(k+(a+1)):=by
  rw [pow_add,add_comm]
  exact lt_of_lt_of_le (Nat.add_lt_add_left I.1 _) (by
    rw [←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ X)

theorem Within.lower (I:Within p a D k z w u) (s:F) (d:ℕ) (X:x<p^(a+1)):
    p^k*load (a+1) d s w x≤load (k+(a+1)) (D+d) s z (u+p^k*x):=by
  let f₀ (y:ℕ):=u+p^k*y
  have inj:Function.Injective f₀:=fun _ _ h=>Nat.eq_of_mul_eq_mul_left
    (Nat.pow_pos (prime p).pos) (Nat.add_left_cancel h)
  have sub:(range (p^(a+1))).image f₀⊆range (p^(k+(a+1))):=by
    intro i hi
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hi
    exact mem_range.mpr (I.lt (mem_range.mp hy))
  unfold load
  apply le_trans _ (sum_le_sum_of_subset sub)
  rw [sum_image inj.injOn,mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro y hy
  simp only [f₀,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_sub_add_left_eq_sub,←mul_sub]
  rw [I.2 x X y (mem_range.mp hy),add_comm D k,pow_add _ k,mul_assoc,scale_wt,scale_out]

#print axioms Within.lower

end Peaks

end Depth

end Torus.Pencil.Arbor
