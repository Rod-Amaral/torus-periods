import TorusFiveVoteDepth
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d t k:ℕ} {f:ℕ→ZMod p} {A B C i j l r:ZMod p}

theorem Feasible.vote_bound (ha:0<a) (ho:2<p) (h:Feasible p (a+t+2) n z)
    (b:Prefix p (a+t+2) (d+t) z) (v:¬Prefix p (a+t+2) (d+t+1) z)
    (e:DecidedBy p (a+t+2) (t+1) (d+t+1) z) :
    min (heightIndex p (a+1)+t) (heightIndex p (a+3))+(d+t)+2≤n := by
  by_cases small:n<heightIndex p (a+3)+(d+t)+2
  · obtain ⟨f,w⟩ := b.tint
    obtain ⟨A,_,g⟩ := (w.votes ha ho h (w.moves v) e small).any
    have := g 0 (by intro j hj;omega)
    omega
  omega

theorem Feasible.vote_digits (ha:1<a) (ho:2<p) (ht:0<t) (hd:t≤d+1)
    (h:Feasible p (a+t) n z)
    (b:Prefix p (a+t) d z) (v:¬Prefix p (a+t) (d+1) z)
    (e:DecidedBy p (a+t) t (d+1) z) :
    min (heightIndex p a+t+1) (heightIndex p (a+2)+2)+d≤n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [show a.succ+t.succ=a+t+2 by omega] at h b v e
  have g : min (heightIndex p (a+1)+t) (heightIndex p (a+3))+d+2≤n := by
    have eq := Nat.sub_add_cancel (show t≤d by omega)
    apply Feasible.vote_bound (d:=d-t) (t:=t) (a:=a) (by omega) ho h
      (by rwa [eq]) (by rwa [eq]) (by rwa [eq]) |>.trans' (by rw [eq])
  change min (heightIndex p (a+1)+t.succ+1) (heightIndex p (a+3)+2)+d≤n
  omega

theorem Feasible.vote_exact_cost (ha:1<a) (ho:2<p) (ht:0<t) (hd:t≤d+1)
    (cost:heightIndex p a+t≤heightIndex p (a+2)+1)
    (h:Feasible p (a+t) n z)
    (b:Prefix p (a+t) d z) (v:¬Prefix p (a+t) (d+1) z)
    (e:DecidedBy p (a+t) t (d+1) z) :
    heightIndex p a+d+1+t≤n := by
  have := h.vote_digits ha ho ht hd b v e
  omega

#print axioms Feasible.vote_digits
#print axioms Feasible.vote_exact_cost
end Torus.Pencil
