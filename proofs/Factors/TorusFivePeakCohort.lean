import TorusFivePeakGap
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d:ℕ} {r i l:ZMod p}

theorem Feasible.external_limit (ha:0<a)
    (h:Feasible p (a+2) (n+1) z) (tight:n≤heightIndex p (a+1)+d)
    (b:Prefix p (a+1) d (child z i)) (nr:r≠0)
    {v:ℕ} (same:∀ x<p^(a+1), v≤cross (a+1) d r z i x) : 2*v≤p^(a+1) := by
  obtain ⟨x,hx,t⟩ := (h.restrict i).half ha b tight nr
  have g := load_any (d:=d) h.free (put_lt i hx) nr
  rw [load_step h.lip,pow_succ'] at g
  have gg := Nat.mul_le_mul_left p t
  rw [mul_left_comm] at gg
  rw [pow_succ']
  have := same _ hx
  omega

def Cohort (a d:ℕ) (z:ℕ→ℤ) (i l:F) (c:ℤ) (S:Finset ℕ) :=
  ∀ x<p^a, ∀ y∈S, z (put l y)-z (put i x) ≡ (p:ℤ)^d*c [ZMOD (p:ℤ)^(d+1)]

variable {S:Finset ℕ} {c:ℤ}

theorem Cohort.price (ha:0<a) (s:Cohort (a+1) d z i l c S)
    (sub:S⊆range (p^(a+1))) (mass:p^(a+1)<2*S.card)
    (h:Feasible p (a+2) n z) (li:l≠i) (nc:(c:F)≠0) :
    heightIndex p (a+1)+d+2≤n := by
  by_contra! e
  have pos := Nat.pow_pos (prime p).pos (n:=a+1)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<S.card by omega)
  have b : Prefix p (a+1) d (child z i) := by
    intro x hx v hv
    have g := (s v hv y hy).trans (s x hx y hy).symm
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_left,dy h.lip,pow_succ'] at g
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr (prime p).ne_zero)).mp g
  let r:F := (c:F)/(l-i)
  have nr : r≠0 := div_ne_zero nc (sub_ne_zero.mpr li)
  apply mass.not_ge
  apply (h.raise_height (b:=heightIndex p (a+1)+d+1) (by omega)).external_limit ha le_rfl b nr
  intro x hx
  unfold cross
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l))
  rw [←card_filter]
  apply card_le_card
  intro v hv
  refine mem_filter.mpr ⟨sub hv,li,?_⟩
  rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc]
  apply (s x hx v hv).trans
  rw [pow_succ]
  apply Int.ModEq.mul_left'
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm

#print axioms Feasible.external_limit
#print axioms Cohort.price
end Torus.Pencil
