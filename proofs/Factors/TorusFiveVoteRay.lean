import TorusFiveVoteColor
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d t k:ℕ} {f:ℕ→ZMod p} {A B C i j l r:ZMod p}

def mass (p a d:ℕ) (z:ℕ→ℤ) (i:ZMod p) (x:ℕ) (r l:ZMod p) :=
  ∑ y∈range (p^a), if l≠i ∧ matchAt p d 0 r ((put l y:ℤ)-put i x)
    (z (put l y)-z (put i x)) then 1 else 0

theorem Tint.count (v:Tint p (a+1) d z f) {x:ℕ} (hx:x<p^a)
    (fA:f (put i x)=A) (li:l≠i) (rel:B-A=r*(l-i)) :
    groupSize p a (f ∘ put l) B ≤ mass p a d z i x r l := by
  unfold mass
  rw [←card_filter]
  apply card_le_card
  intro y hy
  obtain ⟨hy,c⟩ := mem_filter.mp hy
  change f (put l y)=B at c
  refine mem_filter.mpr ⟨hy,li,?_⟩
  rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc]
  apply (v _ (put_lt i hx) _ (put_lt l (mem_range.mp hy))).trans
  rw [pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val,c,fA]
  exact rel

theorem Tint.no_double (v:Tint p (a+1) d z f) (h:Feasible p (a+1) n z)
    (pr:Present p a (f ∘ put i) A) (u:Majority p a (f ∘ put j) B)
    (w:Majority p a (f ∘ put l) C) (ji:j≠i) (li:l≠i) (jl:j≠l)
    (nr:r≠0) (e:B-A=r*(j-i)) (g:C-A=r*(l-i)) : False := by
  obtain ⟨x,hx,c⟩ := pr
  have b := v.count hx c ji e
  have b' := v.count hx c li g
  have m := load_any (d:=d) h.free (put_lt i hx) nr
  rw [load_step h.lip] at m
  have t : mass p a d z i x r j + mass p a d z i x r l ≤ cross a d r z i x := by
    let W := mass p a d z i x r
    change W j + W l ≤ ∑ u:F, W u
    rw [←add_sum_erase _ W (mem_univ j)]
    exact Nat.add_le_add_left (single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨jl.symm,mem_univ l⟩)) _
  unfold Majority at u w
  omega

theorem Tint.agree_heavy (v:Tint p (a+1) d z f) (h:Feasible p (a+1) n z)
    (common:∀ i:F, Present p a (f ∘ put i) A)
    (u:Majority p a (f ∘ put j) B) (w:Majority p a (f ∘ put l) C)
    (ba:B≠A) (ca:C≠A) : B=C := by
  by_cases jl:j=l
  · subst l; exact u.unique w
  by_contra bc
  let R := (B-C)/(j-l)
  have nr : R≠0 := div_ne_zero (sub_ne_zero.mpr bc) (sub_ne_zero.mpr jl)
  let i := j-(B-A)/R
  have e : B-A=R*(j-i) := by
    unfold i
    rw [sub_sub_cancel,mul_div_cancel₀ _ nr]
  have g : C-A=R*(l-i) := by
    have d : R*(j-l)=B-C := div_mul_cancel₀ _ (sub_ne_zero.mpr jl)
    linear_combination e+d
  have ji : j≠i := by intro eq;rw [eq,sub_self,mul_zero] at e; exact ba (sub_eq_zero.mp e)
  have li : l≠i := by intro eq;rw [eq,sub_self,mul_zero] at g; exact ca (sub_eq_zero.mp g)
  exact v.no_double h (common i) u w ji li jl nr e g

#print axioms Tint.agree_heavy
end Torus.Pencil
