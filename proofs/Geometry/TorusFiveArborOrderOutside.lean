import TorusFiveArborOrder729
import TorusFiveArborLevelClear
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

namespace Orders
variable {q J K M L:ℕ} {w:ℕ→ℤ} {g:ℕ→ℕ}

def exterior (M d J:ℕ) (s:F) (z:ℕ→ℤ) (x:ℕ):ℕ:=
  ∑y∈range (p^M),wt J d s ((y:ℤ)-x) (z y-z x)

omit [Fact p.Prime] in
theorem unchanged (I:(p:ℤ)^J∣(x:ℤ)-u) (Z:(p:ℤ)^(J+d)∣z x-z u):
    exterior M d J r z u=exterior M d J r z x:=by
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro b hb
  have K:=mem_range.mp hb
  have C:= (Int.ModEq.refl (n:=(p:ℤ)^J) (y:ℤ)).sub (Int.modEq_iff_dvd.mpr I)
  have D:Exact p b ((y:ℤ)-u) ↔ Exact p b ((y:ℤ)-x):=by
    rw [Exact,Exact,(C.of_dvd (pow_dvd_pow _ (show b≤J by omega))).dvd_iff,
      (C.of_dvd (pow_dvd_pow _ (show b+1≤J by omega))).dvd_iff]
  have A:=(Int.ModEq.refl (n:=(p:ℤ)^(J+d)) (z y)).sub (Int.modEq_iff_dvd.mpr Z)
  have W:=A.of_dvd (pow_dvd_pow _ (show b+1+d≤J+d by omega))
  have V:=(C.of_dvd (pow_dvd_pow _ (show b+1≤J by omega))).mul_left (r.val:ℤ)
  have U:(p:ℤ)^d*r.val*(y-u) ≡ (p:ℤ)^d*r.val*(y-x) [ZMOD (p:ℤ)^(b+1+d)]:=by
    rw [add_comm _ d,pow_add _ d,mul_assoc,mul_assoc]
    exact V.mul_left'
  have R:matchAt p d b r ((y:ℤ)-u) (z y-z u) ↔ matchAt p d b r ((y:ℤ)-x) (z y-z x):=
    ⟨fun T=>(W.symm.trans T).trans U,fun T=>(W.trans T).trans U.symm⟩
  simp only [D,R]

omit [Fact p.Prime] in
theorem separate (L:J<M):
    exterior M d J r z x+slice M d J r z x≤load M d r z x:=by
  unfold exterior slice load
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro y _
  split
  next E=>
    have Z:wt J d r ((y:ℤ)-x) (z y-z x)=0:=by
      apply sum_eq_zero
      intro b hb
      exact ite_eq_right (fun T=>(mem_range.mp hb).ne (exact_unique T.1 E))
    rw [Z,zero_add]
  rw [add_zero]
  exact sum_le_sum_of_subset (range_mono L.le)

#print axioms unchanged
#print axioms separate

end Orders

end Depth

end Torus.Pencil.Arbor
