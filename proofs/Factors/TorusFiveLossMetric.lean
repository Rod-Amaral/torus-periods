import TorusFiveLossScale
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}


variable {A N:ℕ} {Z:ℕ→ℤ}

theorem Below.everywhere (odd:2<p) (h:Feasible p A N Z) (le:N≤2*A+1)
    (u:Below p A N Z (a+1) n z) (live:¬Quiet p (a+1) z) :
    Scale p (a+1) 0 z := by
  induction a generalizing n z with
  | zero =>
    have H := u.valid h
    have act : Active (root p z) := Classical.byContradiction
      (fun flat => live (all_quiet H.lip flat (fun _ => zero_quiet p _)))
    exact ⟨fun _ _ _ _ _ v => H.lip v,fun _ e => sharp_unit H.lip act e⟩
  | succ a ih =>
    have H := u.valid h
    refine ⟨fun _ _ _ _ _ v => H.lip v,?_⟩
    intro x hx
    by_cases act:Active (root p z)
    · exact sharp_unit H.lip act hx
    obtain ⟨i,y,hy,rfl⟩ := breakdown hx
    cases n with
    | zero => have := H.high_odd odd;omega
    | succ n =>
      have t := ih (u.branch i) (u.no_exit odd h le live act i)
      exact (t.2 y hy).branch H.lip

theorem Below.metric (odd:2<p) (h:Feasible p A N Z) (le:N≤2*A+1)
    (u:Below p A N Z (a+1) n z) :
    ∃ d, heightIndex p (a+1)+d≤n ∧ Scale p (a+1) d z := by
  induction n generalizing z with
  | zero => have := (u.valid h).high_odd odd;omega
  | succ n ih =>
    have H := u.valid h
    by_cases q:Quiet p (a+1) z
    · obtain ⟨d,l,v⟩ := ih (u.lower q)
      exact ⟨d+1,Nat.succ_le_succ l,v.lift H.lip q⟩
    exact ⟨0,(feasible_iff (Nat.succ_pos a) (H.high_odd odd).le).mp ⟨_,H⟩,
      u.everywhere odd h le q⟩

theorem Feasible.critical_sharp (odd:2<p) (h:Feasible p (a+2) (2*(a+2)+1) z)
    (hx:x<p^(a+2)) : SharpAt p (a+2) 0 z x :=
  (Below.everywhere odd h le_rfl .start (not_quiet odd ⟨h.lip,h.free⟩)).2 x hx

theorem Scale.unique {e:ℕ} (u:Scale p a d z) (v:Scale p a e z) : d=e := by
  have cmp {d e:ℕ} (s:Scale p a d z) (t:Scale p a e z) : e≤d := by
    have hx : 0<p^a := Nat.pow_pos (prime p).pos
    obtain ⟨y,hy,j,_,g,k⟩ := s.2 0 hx
    by_contra! h
    exact k.2 ((pow_dvd_pow _ (show j+d+1≤j+e by omega)).trans (t.1 _ hx _ hy j g.1))
  exact le_antisymm (cmp v u) (cmp u v)

#print axioms Below.metric
#print axioms Feasible.critical_sharp
#print axioms Scale.unique
end Torus.Pencil
