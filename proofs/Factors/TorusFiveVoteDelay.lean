import TorusFiveVoteBound
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d t k:ℕ} {f:ℕ→ZMod p} {A B C i j l r:ZMod p}

theorem odd_index (ha:1<a) (ho:2<p) : 2*a+1≤heightIndex p a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤a by omega)
  rw [add_comm 2 k]
  by_contra! no
  obtain ⟨z,h⟩ := attained p (show 0<k+2 by omega)
  have w := h.raise_height (b:=2*(k+2)) (by omega)
  exact no_graph ho (z:=z) (a:=k) ⟨w.lip,w.free⟩

theorem Feasible.delay (ha:1<a) (ho:2<p) (ht:0<t) (hd:t≤d+1)
    (h:Feasible p (a+t) n z)
    (b:Prefix p (a+t) d z) (v:¬Prefix p (a+t) (d+1) z)
    (e:DecidedBy p (a+t) t (d+1) z) :
    2*(a+t)+1+(d+1-t)≤n+(t-5) := by
  have := h.vote_digits ha ho ht hd b v e
  have x := odd_index ha ho
  have y := odd_index (show 1<a+2 by omega) ho
  omega

theorem Feasible.latest (ha:1<a) (ho:2<p) (ht:0<t) (hd:t≤d+1)
    (h:Feasible p (a+t) (2*(a+t)+1) z)
    (b:Prefix p (a+t) d z) (v:¬Prefix p (a+t) (d+1) z)
    (e:DecidedBy p (a+t) t (d+1) z) :
    d+1≤t+(t-5) := by
  have := h.delay ha ho ht hd b v e
  omega

theorem Feasible.no_delay (ha:1<a) (ho:2<p) (hd:0<d) (short:d≤5)
    (h:Feasible p (a+d) (2*(a+d)+1) z)
    (b:Prefix p (a+d) d z) (v:¬Prefix p (a+d) (d+1) z) :
    ¬DecidedBy p (a+d) d (d+1) z := by
  intro e
  have g := h.latest ha ho hd (Nat.le_succ _) b v e
  omega

theorem Feasible.critical_tail (ha:1<a) (ho:2<p) (short:d≤3)
    (h:Feasible p (a+(d+1)) (2*(a+(d+1))+1) z)
    (b:Prefix p (a+(d+1)) d z) (v:¬Prefix p (a+(d+1)) (d+1) z) :
    heightIndex p a=2*a+1 := by
  have e : DecidedBy p (a+(d+1)) (d+1) (d+1) z := fun _ _ _ _ dx => h.lip dx
  have g := h.vote_digits ha ho (by omega) le_rfl b v e
  have x := odd_index ha ho
  have y := odd_index (show 1<a+2 by omega) ho
  omega

#print axioms Feasible.delay
#print axioms Feasible.no_delay
#print axioms Feasible.critical_tail
end Torus.Pencil
