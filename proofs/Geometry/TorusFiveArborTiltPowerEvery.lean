import TorusFiveArborTiltZoom
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy
variable [Fact p.Prime]
local notation "F" => ZMod p

variable {u:ℤ→ℤ}

theorem zoom_abundant (H:Abundant (p^(a+1)) k d f V)
    {y:ℤ} (C:∀i∈V,(f i).2 ≡ y [ZMOD p]) (x:ℤ):
    Abundant (p^a) k d (zoom p f x y) (pick p (fun _=>x) f V):=by
  rw [pow_succ'] at H
  refine ⟨zoom_bound H.1 C x,?_⟩
  have K:=(project_abundant (Nat.pow_pos (Fact.out (p:=p.Prime)).pos) H 0 x).2
  simpa only [zero_mul,zero_add] using K

theorem power_every (small:d*d<p) (H:Abundant (p^a) k d f V)
    (U:Compatible p a u):(pick (p^a) u f V).card≤k:=by
  induction a generalizing k f V u with
  | zero=>
    rw [pow_zero]
    apply (card_filter_le _ _).trans
    have B:=bound_sum (Nat.pow_pos (Fact.out (p:=p.Prime)).pos) H.1
    simpa using B
  | succ a ih=>
    have P:=Nat.pow_pos (Fact.out (p:=p.Prime)).pos (n:=a+1)
    obtain ⟨v,E,W⟩:=(shapePower small H).range P H
    rw [←rows_sum (p:=p) f,←E]
    apply sum_le_sum
    intro y _
    have C:∀i∈row f V y,(f i).2 ≡ y.val [ZMOD p]:=by
      intro i hi
      rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
      exact (mem_filter.mp hi).2
    have R:Abundant (p^(a+1)) (v y) d f (row f V y):=⟨(W y).1,(W y).2.2⟩
    rw [row_pick,←zoom_every U C]
    exact ih (zoom_abundant R C _) (lower_compatible U _)

#print axioms power_every

end Energy

end Torus.Projection
