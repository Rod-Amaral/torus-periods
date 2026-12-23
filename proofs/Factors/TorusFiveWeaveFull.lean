import TorusFiveWeaveActive
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {i j k l : ZMod p}

theorem DistinctRows.refill (ha:0<a) (D : DistinctRows p (a+1) z)
    (h : Feasible p (a+2) (heightIndex p (a+1)+3) z)
    (ji:j≠i) (same : root p z j=root p z i) {r:F} (nr:r≠0) :
    ∃ x<p^(a+1), load (a+1) 2 r (child z i) x=p^a := by
  obtain ⟨c,nc,s⟩ := D.sep (by omega) h ji same
  obtain ⟨v,nv,av⟩ := s.absent_nonzero h ji nc
  have g := h.restrict i
  have q := prefix_quiet g.lip (s.initial h.lip) av
  have gc := g.cut q
  have q' : Quiet p (a+1) (Torus.Tree.cut p (a+1) (child z i)) := by
    apply spare gc.lip (limited gc.free) nv
    intro x hx
    rw [←shift_load g.lip q 0 v hx,av _ hx]
    exact Nat.pow_pos (prime p).pos
  obtain ⟨x,hx,full⟩ := minimum_fill ha (gc.cut q') nr
  exact ⟨x,hx,by rw [shift_load g.lip q 1 r hx,shift_load gc.lip q' 0 r hx]; exact full⟩

theorem DistinctRows.isolate (ha:0<a) (D : DistinctRows p (a+1) (child z i))
    (h : Feasible p (a+3) (heightIndex p (a+1)+4) z)
    (kj:k≠j) (same : root p (child z i) k=root p (child z i) j)
    {r:F} (nr:r≠0) :
    ∃ x<p^(a+1), cross (a+2) 2 r z i (put j x)=0 := by
  obtain ⟨x,hx,full⟩ := D.refill ha (h.restrict i) kj same nr
  have le := load_any (d:=2) h.free (put_lt i (put_lt j hx)) nr
  rw [load_step h.lip,load_step (Lip.sub h.lip i),full,
    pow_succ' p (a+1),pow_succ' p a,mul_add] at le
  exact ⟨x,hx,by omega⟩

#print axioms DistinctRows.isolate
end Torus.Pencil
