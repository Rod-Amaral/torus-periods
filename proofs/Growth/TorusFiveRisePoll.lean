import TorusFiveRiseVote
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}


variable {f:ℕ→ZMod p}

theorem Below.live_poll (ha:0<a) (odd:2<p) (h:Feasible p A N Z) (le:N≤2*A+1)
    (u:Below p A N Z (a+t+2) n z) (live:¬Quiet p (a+t+2) z)
    (v:Tint p (a+t+2) (d+t) z f) (m:Moves p (a+t+2) f)
    (b:DecidedBy p (a+t+2) (t+1) (d+t+1) z) :
    Vote p (a+t+2) f (Earns p a t d n z f) := by
  induction t generalizing n z f with
  | zero=>exact v.initial_vote (t:=0) (d:=d) ha (u.valid h) m (v.first b)
  | succ t ih=>
    have H:=u.valid h
    have v' : Tint p (a+t+3) (d+t+1) z f := v
    by_cases first:First p (a+t+2) f
    · exact v.initial_vote ha H m first
    rw [frozen_iff] at first
    push Not at first
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero
      (show n≠0 by have:=H.high_odd odd;omega)
    have flat:¬Active (root p z):=by
      have pre:Prefix p (a+t+3) (d+t+1) z:=by
        intro x hx y hy
        rw [((v' x hx y hy).of_dvd (pow_dvd_pow _ (Nat.le_succ (d+t+1)))).dvd_iff]
        exact dvd_mul_right _ _
      exact pre.flat
    have active:=u.no_exit odd h le live flat
    let V (i:F) := Earns p a t d n (child z i) (f ∘ put i)
    have poll : Poll p (a+t+2) f V := by
      refine ⟨first,?_,?_⟩
      · intro i mi
        exact ih (u.branch i) (active i) (v'.down H.lip i) mi (b.down H.lip i)
      · intro i _ _ _ B mb j C fix
        exact v'.same_live H (active j) (Nat.succ_pos _) mb fix
    exact poll.combine odd v H (fun _ x => x.1) (fun _ _ pay out => Earns.up H v' pay out)

#print axioms Below.live_poll

end Torus.Pencil
