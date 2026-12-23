import TorusFiveArborLevelWindow
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

/-- If no input has two independently witnessed empty slots, the first
    varying digit of a nonquiet graph can only be the last input digit. -/
theorem late (odd:2<p) (H:Feasible p (a+1) (a+1+(b+1)) z)
    (live:¬Quiet p (a+1) z) (single:¬Vacant p a b 2 z):Prefix p (a+1) a z:=by
  induction a generalizing z with
  | zero=>intro x hx y hy;rw [pow_zero];exact one_dvd _
  | succ a ih=>
    have H':Feasible p (a+2) (a+1+(b+1)+1) z:=by
      rw [show a+1+(b+1)+1=a+2+(b+1) by omega]
      exact H
    have flat:¬Active (root p z):=by
      intro A
      obtain ⟨i,l,li,E⟩:=H.duplicate odd
      obtain ⟨k,w⟩:=(H'.restrict i).walk odd
      obtain ⟨x,hx,S,c,G⟩:=w.empty odd (H'.restrict i)
      obtain ⟨r,R⟩:=card_pos.mp (show 0<S.card by rw [c];exact w.positive)
      have V:Vacant p a b 1 (child z i):=
        ⟨x,hx,{r},card_singleton _,fun u h=>by rw [mem_singleton.mp h];exact G _ R⟩
      exact single (V.step H A li E)
    have rest (i:F):¬Quiet p (a+1) (child z i):=by
      intro Q
      obtain ⟨r,R,s,S,N⟩:=one_lt_card.mp (show 1<(units p).card by rw [units_card];omega)
      have P:=Nat.pow_pos (prime p).pos (n:=a+1)
      apply single
      refine ⟨_,put_lt i P,{(0,r),(0,s)},card_pair (by simp [N]),?_⟩
      intro w hw
      rcases mem_insert.mp hw with e|e
      · rw [e];exact ⟨Nat.zero_le _,H.exit_holes live flat Q r R _ P⟩
      rw [mem_singleton.mp e];exact ⟨Nat.zero_le _,H.exit_holes live flat Q s S _ P⟩
    exact H.live_join flat rest (fun i=>ih (H'.restrict i) (rest i)
      (fun V=>single (V.keep H)))

theorem oneVacancy (odd:2<p) (H:Feasible p (a+1) (a+1+(b+1)) z)
    (live:¬Quiet p (a+1) z) (single:¬Vacant p a b 2 z) (le:D≤a) (N:s≠0):
    ∃x<p^(a+1),p^a≤2*load (a+1) D s z x:=by
  have P:=(late odd H live single).lower le
  apply (P.dichotomy H.lip s).resolve_left
  intro L
  apply live
  cases D with
  | zero=>
    apply spare H.lip (limited H.free) N
    intro x hx
    rw [L x hx]
    exact Nat.pow_pos (prime p).pos
  | succ D=>exact prefix_quiet H.lip P L

#print axioms late
#print axioms oneVacancy

end Depth

end Torus.Pencil.Arbor
