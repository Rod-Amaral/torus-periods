import TorusFiveArborConcordSparse
import TorusFiveArborEnergyTight
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p
variable {c e j u v:ℕ}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy

def Shut (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (A:ZMod p):Prop:=
  ∀r:ZMod p,r≠0 → Blank p a d z f A r

theorem outer_sum (T:Tint p (a+2) d z f)
    (miss:∀l:F,l≠i → ∀y<p^(a+1),f (put l y)≠A)
    (X:x<p^(a+1)) (U:f (put i x)=A):
    (p-1)*p^(a+1)≤∑r∈units p,cross (a+1) d r z i x:=by
  unfold cross
  rw [sum_comm]
  apply le_trans _ (sum_le_sum_of_subset (erase_subset i (univ:Finset (ZMod p))))
  have e:(p-1)*p^(a+1)=∑_∈univ.erase i,p^(a+1):=by simp [card_erase_of_mem,ZMod.card]
  rw [e]
  apply sum_le_sum
  intro l hl
  have li: l≠i:=(mem_erase.mp hl).1
  rw [sum_comm]
  calc
    p^(a+1)=∑_∈range (p^(a+1)),1:=by simp
    _ ≤ _:=by
      apply sum_le_sum
      intro y hy
      have Y:=mem_range.mp hy
      let r:F := (f (put l y)-A)/(l-i)
      have nr:r≠0:=div_ne_zero (sub_ne_zero.mpr (miss l li y Y)) (sub_ne_zero.mpr li)
      apply le_trans _ (single_le_sum (fun _ _=>Nat.zero_le _) (mem_units.mpr nr))
      rw [ite_eq_left (show l≠i ∧ matchAt p d 0 r ((put l y:ℤ)-put i x)
        (z (put l y)-z (put i x)) from ⟨li,?_⟩)]
      rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc]
      apply (T _ (put_lt i X) _ (put_lt l Y)).trans
      rw [pow_succ]
      apply Int.ModEq.mul_left'
      rw [←ZMod.intCast_eq_intCast_iff]
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val,U]
      exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

theorem close_child (H:Feasible p (a+2) n z) (T:Tint p (a+2) d z f)
    (miss:∀l:F,l≠i → ∀y<p^(a+1),f (put l y)≠A):
    Shut p a d (child z i) (f ∘ put i) A:=by
  intro r R
  constructor
  · intro x X y Y C B
    have Q:=(T.diff (put_lt i X) (put_lt i Y)).mp (C.trans B.symm)
    rw [dy H.lip,pow_succ'] at Q
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp Q
  intro x X C
  have U (s:F) (S:s∈units p) := load_any (d:=d) H.free (put_lt i X) (mem_units.mp S)
  have V: (∑s∈units p,load (a+2) d s z (put i x)) ≤ (p-1)*p^(a+1):=by
    simpa only [sum_const,units_card,smul_eq_mul] using sum_le_sum U
  simp_rw [load_step H.lip] at V
  rw [sum_add_distrib] at V
  have Z:=outer_sum T miss X C
  have L:p*load (a+1) d r (child z i) x≤∑s∈units p,p*load (a+1) d s (child z i) x:=
    single_le_sum (f:=fun s=>p*load (a+1) d s (child z i) x) (fun _ _=>Nat.zero_le _) (mem_units.mpr R)
  exact (mul_eq_zero.mp (show p*load (a+1) d r (child z i) x=0 by omega)).resolve_left
    (prime p).ne_zero
end Torus.Pencil.Arbor.Depth
