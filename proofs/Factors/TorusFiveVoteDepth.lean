import TorusFiveVoteEarn
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d t k:ℕ} {f:ℕ→ZMod p} {A B C i j l r:ZMod p}

theorem Tint.first (v:Tint p (a+2) d z f) (b:DecidedBy p (a+2) 1 (d+1) z) :
    First p (a+1) f := by
  intro i x hx
  have pos := Nat.pow_pos (prime p).pos (n:=a+1)
  apply (v.diff (put_lt i hx) (put_lt i pos)).mpr
  apply b _ (put_lt i hx) _ (put_lt i pos)
  rw [dx,pow_one]
  exact dvd_mul_right _ _

theorem Tint.solo_rule (ha:0<a)
    (v:Tint p (a+t+3) (d+t+1) z f)
    (h:Feasible p (a+t+3) (n+1) z)
    (b:DecidedBy p (a+t+3) (t+2) (d+t+2) z)
    (small:n+1<heightIndex p (a+3)+(d+t+1)+2)
    (m:Moves p (a+t+2) (f ∘ put i))
    (alone:Solo (Earns p a t d n (child z i) (f ∘ put i)) A)
    (maj:Majority p (a+t+2) (f ∘ put i) B)
    (fix:Solid p (a+t+2) (f ∘ put j) C) : B=C := by
  cases t with
  | zero =>
    have u := v.down h.lip i
    obtain ⟨x,y,ne,s,t⟩ := u.pair_earn (t:=0) ha (h.restrict i) m
      (u.first (b.down h.lip i))
    exact (ne ((alone _ s).trans (alone _ t).symm)).elim
  | succ t =>
    have e := index_steps p (a:=a+3) (by omega) t
    rw [show a+3+t=a+t.succ+1+1 by omega] at e
    exact v.same_maj (a:=a+t.succ+1) (by omega) h (by omega) maj fix

theorem Tint.votes (ha:0<a) (ho:2<p) (v:Tint p (a+t+2) (d+t) z f)
    (h:Feasible p (a+t+2) n z) (m:Moves p (a+t+2) f)
    (b:DecidedBy p (a+t+2) (t+1) (d+t+1) z)
    (small:n<heightIndex p (a+3)+(d+t)+2) :
    Vote p (a+t+2) f (Earns p a t d n z f) := by
  induction t generalizing n z f with
  | zero => exact v.initial_vote (t:=0) (d:=d) ha h m (v.first b)
  | succ t ih =>
    have v' : Tint p (a+t+3) (d+t+1) z f := v
    by_cases first:First p (a+t+2) f
    · exact v.initial_vote ha h m first
    rw [frozen_iff] at first
    push Not at first
    have pos := h.index_le (by omega)
    have lb := index_le p (show 0<a+t.succ+2 by omega)
    have tt := lb.trans pos
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    let V (i:F) := Earns p a t d n (child z i) (f ∘ put i)
    have poll : Poll p (a+t+2) f V := by
      refine ⟨first,?_,?_⟩
      · intro i mi
        exact ih (v'.down h.lip i) (h.restrict i) mi (b.down h.lip i) (by omega)
      · intro i A mi solo B mb j C fix
        exact v'.solo_rule ha h b small mi solo mb fix
    exact poll.combine ho v h (fun _ x => x.1) (fun _ _ pay out => Earns.up h v' pay out)

#print axioms Tint.votes
end Torus.Pencil
