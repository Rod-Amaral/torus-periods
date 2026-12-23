import TorusFiveArborTiltEvery
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy
variable [Fact p.Prime]
local notation "F" => ZMod p

noncomputable def mass (w:F→F→ℕ):ℕ:=∑y,∑x,w y x
noncomputable def scan (w:F→F→ℕ) (t c:F):ℕ:=∑y,w y (t*y+c)

theorem scan_sum (w:F→F→ℕ) (t:F):∑c,scan w t c=mass w:=by
  unfold scan mass
  rw [sum_comm]
  exact sum_congr rfl fun y _=>Equiv.sum_comp (Equiv.addLeft (t*y)) (w y)

theorem beam (w:F→F→ℕ) (y x:F):
    (∑t,scan w t (x-t*y))+(∑c,w y c)=mass w+p*w y x:=by
  unfold scan mass
  rw [sum_comm]
  have E (v:F):(∑t,w v (t*v+(x-t*y)))+(if v=y then ∑c,w v c else 0)=
      (∑c,w v c)+(if v=y then p*w y x else 0):=by
    by_cases h:v=y
    · subst v
      simp [ZMod.card,add_comm]
    have K:=((Equiv.mulRight₀ (v-y) (sub_ne_zero.mpr h)).trans (Equiv.addRight x)).sum_comp (w v)
    rw [ite_eq_right h,ite_eq_right h,add_zero,add_zero,←K]
    apply sum_congr rfl
    intro t _
    change w v _=w v (t*(v-y)+x)
    ring_nf
  have K:=sum_congr (s₁:=univ) rfl (fun v _=>E v)
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using K

theorem double_sum (w g:F→F→ℕ):
    (∑y,∑x,w y x*(∑t,g t (x-t*y)))=∑t,∑c,scan w t c*g t c:=by
  simp only [scan,sum_mul,mul_sum]
  conv_lhs =>
    arg 2
    ext y
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun c y=>w y (t*y+c)*g t c)]
  apply sum_congr rfl
  intro y _
  rw [←Equiv.sum_comp (Equiv.addLeft (t*y)) (fun x=>w y x*g t (x-t*y))]
  simp

#print axioms beam
#print axioms double_sum

end Energy

end Torus.Projection
