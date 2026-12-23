import TorusFiveRiseMatch
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d D t x y b:ℕ} {r i l:ZMod p} {A N:ℕ} {Z:ℕ→ℤ}


omit [Fact p.Prime] in
theorem Prefix.lower (b:Prefix p a d z) (le:t≤d) : Prefix p a t z :=
  fun _ hx _ hy=>(pow_dvd_pow _ le).trans (b _ hx _ hy)

theorem Feasible.live_join (h:Feasible p (a+2) n z)
    (flat:¬Active (root p z)) (live:∀i:F,¬Quiet p (a+1) (child z i))
    (all:∀i:F,Prefix p (a+1) d (child z i)) : Prefix p (a+2) (d+1) z := by
  intro x hx y hy
  obtain ⟨i,x,bx,rfl⟩:=breakdown hx
  obtain ⟨l,y,byr,rfl⟩:=breakdown hy
  have pos:=Nat.pow_pos (prime p).pos (n:=a+1)
  rw [←Int.modEq_iff_dvd]
  refine ((all i).mod_put h.lip bx pos).trans (Int.ModEq.trans ?_ ((all l).mod_put h.lip pos byr))
  by_cases li:l=i
  · rw [li]
  induction d with
  | zero =>
    rw [pow_one,←ZMod.intCast_eq_intCast_iff,residue h.lip,residue h.lip]
    exact Classical.byContradiction fun g=>flat ⟨i,l,g⟩
  | succ d ih =>
    exact h.live_next (live i) (Nat.succ_pos d) (all i) (all l) li
      (ih (fun u=>(all u).lower (Nat.le_succ d)))

theorem Below.lag_prefix (odd:2<p) (h:Feasible p A N Z) (le:N≤2*A+1)
    (u:Below p A N Z (a+1) n z) (live:¬Quiet p (a+1) z)
    (lag:Lag p z t) : Prefix p (a+1) t z := by
  induction a generalizing t n z with
  | zero =>
    have : t=0:=by
      by_contra ht
      exact live (lag.stop (u.valid h).lip (by omega))
    subst t
    intro x hx y hy
    simp
  | succ a ih =>
    cases t with
    | zero=>intro x hx y hy; simp
    | succ t=>
      rw [Lag] at lag
      have H:=u.valid h
      cases n with
      | zero=>have:=H.high_odd odd;omega
      | succ n=>
        have L:=u.no_exit odd h le live lag.1
        exact H.live_join lag.1 L (fun i=>ih (u.branch i) (L i) (lag.2 i))

#print axioms Below.lag_prefix

end Torus.Pencil
