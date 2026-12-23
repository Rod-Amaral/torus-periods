import TorusFiveArborLevelAllPrimes
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

theorem weight_divisor (p:ℕ) [Fact p.Prime] (G:ℕ→ℕ)
    (Q:∀x y:ℕ,(p:ℤ)^d∣(y:ℤ)-x → G y=G x):
    p^(a-d) ∣ ∑x∈range (p^a),G x:=by
  induction d generalizing G a with
  | zero=>
    have H (x):G x=G 0:=Q _ _ (by simp)
    simp only [H,sum_const,card_range,smul_eq_mul,Nat.sub_zero]
    exact dvd_mul_right _ _
  | succ d ih=>
    cases a with
    | zero=>simp
    | succ a=>
      rw [sum_digits,Nat.succ_sub_succ_eq_sub]
      apply dvd_sum
      intro i _
      apply ih (fun x=>G (put i x))
      intro x y E
      apply Q
      rw [dx,pow_succ']
      exact mul_dvd_mul_left _ E

theorem cross_divisor (L:Lip p z) (r i:ZMod p) (a d x:ℕ):
    p^(a-d)∣Torus.Tree.cross a d r z i x:=by
  apply dvd_sum
  intro l _
  apply weight_divisor
  intro y u E
  have B:(put l y:ℤ) ≡ put l u [ZMOD (p:ℤ)^(0+1+d)]:=by
    rw [Int.modEq_iff_dvd,dx,pow_add,pow_one]
    exact mul_dvd_mul_left _ E
  have P:z (put l y) ≡ z (put l u) [ZMOD (p:ℤ)^(0+1+d)]:=
    Int.modEq_iff_dvd.mpr (L (Int.modEq_iff_dvd.mp B))
  have U:=P.sub_right (z (put i x))
  have V:=(B.sub_right (put i x)).mul_left ((p:ℤ)^d*r.val)
  have A:matchAt p d 0 r ((put l u:ℤ)-put i x) (z (put l u)-z (put i x)) ↔
      matchAt p d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=
    ⟨fun T=>(U.trans T).trans V.symm,fun T=>(U.symm.trans T).trans V⟩
  simp only [A]

theorem load_divisor (L:Lip p z) (r:ZMod p) (a d x:ℕ):
    p^(a-d)∣load (a+1) d r z x:=by
  induction a generalizing z x with
  | zero=>simp
  | succ a ih=>
    by_cases D:a<d
    · simp [Nat.sub_eq_zero_of_le D]
    conv_rhs=>rw [←put_self p x,load_step L]
    apply dvd_add (cross_divisor L _ _ _ _ _)
    rw [show a+1-d=a-d+1 by omega,pow_succ']
    exact mul_dvd_mul_left _ (ih (L.sub _) _)

#print axioms load_divisor

end Depth

end Torus.Pencil.Arbor
