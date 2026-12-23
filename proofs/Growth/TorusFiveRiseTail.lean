import TorusFiveRisePoll
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}


theorem Below.live_price (ha:0<a) (odd:2<p) (h:Feasible p A N Z) (le:N≤2*A+1)
    (u:Below p A N Z (a+t+2) n z) (live:¬Quiet p (a+t+2) z)
    (b:Prefix p (a+t+2) t z) (v:¬Prefix p (a+t+2) (t+1) z) :
    heightIndex p (a+1)+2*(t+1)≤n := by
  obtain ⟨f,w⟩:=b.tint
  have H:=u.valid h
  have c:Tint p (a+t+2) (0+t) z f:=by rwa [zero_add]
  have e:DecidedBy p (a+t+2) (t+1) (0+t+1) z:=by
    rw [zero_add]
    exact fun _ _ _ _ dx=>H.lip dx
  obtain ⟨_,_,g⟩:=(u.live_poll ha odd h le live c (w.moves v) e).any
  have :=g 0 (by intro j hj;omega)
  omega

theorem Feasible.tail_index (ha:1<a) (odd:2<p)
    (h:Feasible p (a+(d+1)) (2*(a+(d+1))+1) z)
    (b:Prefix p (a+(d+1)) d z) (v:¬Prefix p (a+(d+1)) (d+1) z) :
    heightIndex p a=2*a+1 := by
  have base:=odd_index ha odd
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
  rw [show a.succ+(d+1)=a+d+2 by omega] at h b v
  have live:¬Quiet p (a+d+2) z:=not_quiet odd ⟨h.lip,h.free⟩
  have g:=Below.live_price (a:=a) (by omega) odd h le_rfl .start live b v
  rw [Nat.succ_eq_add_one] at base ⊢
  omega

theorem Feasible.full_delay (odd:2<p) (h:Feasible p (a+2) (2*(a+2)+1) z)
    (b:Prefix p (a+2) d z) (v:¬Prefix p (a+2) (d+1) z) :
    d<a+2 ∧ ¬DecidedBy p (a+2) d (d+1) z := by
  obtain ⟨t,lt,c,x,hx,y,hy,u,w⟩:=h.first_change odd
  have td:t=d:=by
    have dt:d≤t:=le_of_not_gt fun g=>w.2 ((b.lower g) x hx y hy)
    exact le_antisymm (le_of_not_gt fun g=>v (c.lower g)) dt
  subst t
  exact ⟨lt,fun g=>w.2 (g _ hx _ hy u.1)⟩

#print axioms Feasible.tail_index
#print axioms Feasible.full_delay

end Torus.Pencil
