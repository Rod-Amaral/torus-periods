import TorusFiveRiseSharp
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}


def JointPair (p a s t:ℕ) (z:ℕ→ℤ) :=
  Prefix p a (t+s) z ∧ ∃x<p^a, ∃y<p^a,
    Exact p t ((y:ℤ)-x) ∧ Exact p (t+s) (z y-z x)

theorem JointPair.lift (hz:Lip p z) (q:Quiet p a z)
    (u:JointPair p a d t (Torus.Tree.cut p a z)) : JointPair p a (d+1) t z := by
  obtain ⟨b,x,hx,y,hy,e,w⟩:=u
  refine ⟨?_,x,hx,y,hy,e,?_⟩
  · intro j hj l hl
    rw [cut_diff hz q hj hl,←Nat.add_assoc,pow_succ']
    exact mul_dvd_mul_left _ (b j hj l hl)
  rw [cut_diff hz q hx hy,←Nat.add_assoc]
  exact sharp_mul w

theorem Below.joint (odd:2<p) (h:Feasible p A N Z) (le:N≤2*A+1)
    (u:Below p A N Z (a+1) n z) :
    ∃ d, heightIndex p (a+1)+d≤n ∧ Scale p (a+1) d z ∧
      ∃ t<a+1,JointPair p (a+1) d t z := by
  induction n generalizing z with
  | zero=>have:=(u.valid h).high_odd odd;omega
  | succ n ih =>
    have H:=u.valid h
    by_cases q:Quiet p (a+1) z
    · obtain ⟨d,l,v,t,ht,e⟩:=ih (u.lower q)
      exact ⟨d+1,Nat.succ_le_succ l,v.lift H.lip q,t,ht,e.lift H.lip q⟩
    obtain ⟨t,lt,g,s⟩:=first_lag H.lip q
    exact ⟨0,(feasible_iff (Nat.succ_pos a) (H.high_odd odd).le).mp ⟨_,H⟩,
      u.everywhere odd h le q,t,lt,u.lag_prefix odd h le q g,g.next_pair H.lip lt s⟩

theorem Feasible.first_change (odd:2<p) (h:Feasible p (a+2) (2*(a+2)+1) z) :
    ∃t<a+2, Prefix p (a+2) t z ∧
      ∃x<p^(a+2), ∃y<p^(a+2),Exact p t ((y:ℤ)-x) ∧ Exact p t (z y-z x) := by
  have q:¬Quiet p (a+2) z:=not_quiet odd ⟨h.lip,h.free⟩
  obtain ⟨t,lt,g,s⟩:=first_lag h.lip q
  exact ⟨t,lt,Below.lag_prefix odd h le_rfl .start q g,g.next_pair h.lip lt s⟩

#print axioms Below.joint
#print axioms Feasible.first_change

end Torus.Pencil
