import TorusFiveVoteDelay
import TorusFivePeakSlots
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}

theorem atom_cost (hz:Lip p z) (a b x y:ℕ) :
    (∑ j ∈ range (a+1), if Exact p j ((y:ℤ)-x) then p^j else 0) ≤
    ∑ w ∈ Allowed p (b+1), wt (a+1) w.1 w.2 ((y:ℤ)-x) (z y-z x) := by
  unfold wt
  rw [sum_comm (s:=Allowed p (b+1))]
  apply sum_le_sum
  intro j _
  split
  next h =>
    obtain ⟨w,hw,hm⟩ := some_class h (hz h.1) b
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hw)
    simp only [h,hm,and_self,↓reduceIte,le_refl]
  · exact Nat.zero_le _

theorem atom_total (hz:Lip p z) (a b x:ℕ) :
    (a+1)*(p-1)*p^a ≤ ∑ w ∈ Allowed p (b+1), load (a+1) w.1 w.2 z x := by
  unfold load
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum (fun y _ => atom_cost hz a b x y))
  rw [sum_comm]
  have e := sum_congr (rfl : range (a+1) = range (a+1))
    (fun j hj => count_exact (p:=p) (mem_range.mp hj) x)
  rw [e,sum_const,card_range,smul_eq_mul,mul_assoc]

theorem Feasible.holes (h:Feasible p (a+1) n z) (le:n≤a+1+(b+1)) (hx:x<p^(a+1))
    (sub:S⊆Allowed p (b+1))
    (zero:∀ w∈S, load (a+1) w.1 w.2 z x=0) :
    (a+1)*(p-1)+S.card≤(b+1)*(p-1)+1 := by
  let L (w:ℕ×F) := load (a+1) w.1 w.2 z x
  have g : (a+1)*(p-1)*p^a ≤ ∑ w∈Allowed p (b+1), L w := atom_total h.lip _ _ _
  rw [←sum_sdiff sub,sum_eq_zero (show ∀ w∈S, L w=0 from zero),add_zero] at g
  have t := sum_le_card_nsmul (Allowed p (b+1) \ S) L (p^a) (by
    rintro ⟨d,r⟩ hw
    rcases (allowed_iff.mp (mem_sdiff.mp hw).1).2 with nr | hd
    · exact load_any h.free hx nr
    exact top_limit h.free (by omega) hx r)
  rw [smul_eq_mul] at t
  have l := Nat.le_of_mul_le_mul_right (g.trans t) (Nat.pow_pos (prime p).pos)
  have size := card_sdiff_add_card_eq_card sub
  rw [allowed_size (by omega)] at size
  exact (Nat.add_le_add_right l _).trans_eq size

#print axioms Feasible.holes
end Torus.Pencil
