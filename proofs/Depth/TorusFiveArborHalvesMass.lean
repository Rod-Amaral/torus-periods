import TorusFiveArborHalvesBound
namespace Torus.Pencil.Arbor.Depth.Halves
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

theorem slope (P:PartialPrefix 3 (m+1) d z f A) (L:l≠i)
    (X:x<3^m) (Y:y<3^m) (I:f (put i x)=A) (J:f (put l y)=A)
    (W:¬Related d z (put i x) (put l y)):
    ∃r:F,r≠0 ∧ matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x)):=by
  obtain ⟨b,K⟩:=P _ (put_lt i X) I _ (put_lt l Y) J
  have Q:(b:F)≠0:=by
    intro Z
    apply W
    rw [Related,K,pow_succ]
    exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd b 3).mp Z)
  refine ⟨(b:F)/(l-i),div_ne_zero Q (sub_ne_zero.mpr L),?_⟩
  rw [matchAt,K,show 0+1+d=d+1 by omega,mul_assoc,pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr L)).symm

theorem mass_cost (L:l≠i) (_X:x<3^m) (Y:y<3^m) (J:f (put l y)=A)
    (Z:PartialPrefix 3 m D (child z l) (f ∘ put l) A) (K:d≤D)
    (V:matchAt 3 d 0 r ((put l y:ℤ)-put i x) (z (put l y)-z (put i x))) (H:Lip 3 z):
    groupSize 3 m (f ∘ put l) A≤load (m+1) d r z (put i x):=by
  rw [load_step H]
  have E:mass 3 m d z i x r l≤cross m d r z i x:=
    single_le_sum (f:=mass 3 m d z i x r) (fun _ _=>Nat.zero_le _) (mem_univ l)
  apply le_trans _ (E.trans (Nat.le_add_right _ _))
  unfold groupSize mass
  rw [card_filter]
  apply sum_le_sum
  intro w W
  split
  next C=>
    rw [ite_eq_left (show l≠i ∧ matchAt 3 d 0 r ((put l w:ℤ)-put i x)
      (z (put l w)-z (put i x)) from ⟨L,?_⟩)]
    have B:(↑(3:ℕ):ℤ)^(d+1)∣z (put l w)-z (put l y):=by
      rw [dy H,pow_succ']
      exact mul_dvd_mul_left _ ((pow_dvd_pow _ K).trans (Z _ Y J _ (mem_range.mp W) C))
    rw [matchAt,show 0+1+d=d+1 by omega] at V ⊢
    have T:z (put l y)≡z (put l w) [ZMOD (3:ℤ)^(d+1)]:=Int.modEq_iff_dvd.mpr B
    apply ((T.symm.sub_right _).trans V).trans
    rw [mul_assoc,mul_assoc,pow_succ]
    apply Int.ModEq.mul_left'
    apply (ZMod.intCast_eq_intCast_iff _ _ 3).mp
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast]
  exact Nat.zero_le _
end Torus.Pencil.Arbor.Depth.Halves
