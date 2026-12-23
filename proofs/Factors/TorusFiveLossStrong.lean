import TorusFiveLossExit
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}


theorem Feasible.level_one (odd:2<p) (h:Feasible p (a+2) (a+2+(b+1)) z) :
    1≤b := by
  have g := (feasible_iff (p:=p) (by omega:0<a+2) (by omega:a+2≤a+2+(b+1))).mp ⟨_,h⟩
  have t := index_floor p (by omega:0<a+2)
  rw [floorExp,ite_eq_right odd.ne'] at t
  omega

theorem Feasible.narrow (odd:2<p) (h:Feasible p (a+2) (a+2+(b+1)) z) :
    Deficit p (a+1) b 1 z := by
  induction a using Nat.strong_induction_on generalizing z b with
  | ind a ih =>
    induction b generalizing z with
    | zero => have := h.level_one odd; omega
    | succ b inner =>
      by_cases q:Quiet p (a+2) z
      · exact Deficit.up h.lip q (inner (h.cut q))
      rw [show a+2+(b+1+1)=a+1+(b+1+1)+1 by omega] at h
      by_cases act:Active (root p z)
      · obtain ⟨i,l,li,eq⟩ := h.duplicate odd
        obtain ⟨r,hr,u⟩ := missing_unit li eq
        exact h.root_loss q (no_second h.lip h.free act i) r hr u ((h.restrict i).first_loss odd)
      by_cases v:∃ i:F,Quiet p (a+1) (child z i)
      · obtain ⟨i,hi⟩ := v
        have empty : (rays (root p z) i 1).card=0 := by
          by_contra ne
          obtain ⟨l,hl⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
          have li := (mem_filter.mp hl).2.1
          have eq := (ray_mem li).mp hl
          have same : root p z l=root p z i := Classical.byContradiction fun g => act ⟨_,_,g⟩
          rw [slope,same,sub_self,zero_div] at eq
          exact one_ne_zero eq.symm
        exact h.root_loss q hi 1 (mem_units.mpr one_ne_zero) empty ((h.restrict i).first_loss odd)
      cases a with
      | zero =>
        apply h.last_two odd (by omega) act
        exact fun i => Classical.byContradiction (fun g =>
          v ⟨i,all_quiet (Lip.sub h.lip i) g (fun _ => zero_quiet p _)⟩)
      | succ a =>
        exact Deficit.keep h (ih a (by omega) (h.restrict (0:F)))

#print axioms Feasible.narrow
end Torus.Pencil
