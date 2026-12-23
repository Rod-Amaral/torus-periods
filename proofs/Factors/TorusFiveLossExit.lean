import TorusFiveLossPair
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}


theorem Route.positive (g:Route p a z k) : 0<k := by
  induction g <;> omega

theorem Feasible.first_loss (odd:2<p) (h:Feasible p (a+1) (a+1+(b+1)) z) :
    Deficit p a b 0 z := by
  obtain ⟨k,w⟩ := h.walk odd
  obtain ⟨x,hx,S,c,f⟩ := w.empty odd h
  obtain ⟨⟨d,r⟩,hd⟩ := card_pos.mp (c.symm ▸ w.positive : 0<S.card)
  exact ⟨x,hx,∅,rfl,by simp,d,(f _ hd).1,r,by simp,(f _ hd).2.loss⟩

theorem Feasible.exit_holes (h:Feasible p (a+2) n z)
    (live:¬Quiet p (a+2) z) (flat:¬Active (root p z)) (q:Quiet p (a+1) (child z i))
    (r:F) (hr:r∈units p) (x:ℕ) (hx:x<p^(a+1)) :
    Shield p (a+1) 0 z (put i x) r := by
  have nr := mem_units.mp hr
  have busy : ∃ y<p^(a+2), load (a+2) 0 r z y=p^(a+1) := by
    by_contra! no
    apply live
    apply spare h.lip (limited h.free) nr
    exact fun y hy => lt_of_le_of_ne (load_any h.free hy nr) (no y hy)
  obtain ⟨y,hy,g⟩ := busy
  refine ⟨nr,?_,y,hy,by simp,g⟩
  have empty : (rays (root p z) i r).card=0 := by
    by_contra ne
    obtain ⟨l,hl⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    have li := (mem_filter.mp hl).2.1
    have eq := (ray_mem li).mp hl
    have same : root p z l=root p z i := Classical.byContradiction fun g => flat ⟨_,_,g⟩
    rw [slope,same,sub_self,zero_div] at eq
    exact nr eq.symm
  rw [unit_step h.lip,empty,q x hx r hr]
  simp

theorem Feasible.exit_loss (h:Feasible p (a+2) n z)
    (live:¬Quiet p (a+2) z) (flat:¬Active (root p z)) (q:Quiet p (a+1) (child z i))
    (v:Deficit p a b k (child z i)) :
    Deficit p (a+1) b (p-1+k) z := by
  have u := Deficit.add_units h q (h.exit_holes live flat q) v
  rwa [units_card] at u

theorem Feasible.root_loss (h:Feasible p (a+2) n z)
    (live:¬Quiet p (a+2) z) (q:Quiet p (a+1) (child z i))
    (r:F) (hr:r∈units p) (zero:(rays (root p z) i r).card=0)
    (v:Deficit p a b k (child z i)) :
    Deficit p (a+1) b (k+1) z := by
  have nr := mem_units.mp hr
  have busy : ∃ y<p^(a+2), load (a+2) 0 r z y=p^(a+1) := by
    by_contra! no
    apply live
    apply spare h.lip (limited h.free) nr
    exact fun y hy => lt_of_le_of_ne (load_any h.free hy nr) (no y hy)
  obtain ⟨y,hy,g⟩ := busy
  rw [show k+1=({r}:Finset F).card+k by rw [card_singleton,add_comm]]
  apply Deficit.add_units h q _ v
  rintro s hs x hx
  rw [mem_singleton.mp hs]
  refine ⟨nr,?_,y,hy,by simp,g⟩
  rw [unit_step h.lip,zero,q x hx r hr]
  simp

#print axioms Feasible.exit_loss
#print axioms Feasible.root_loss
end Torus.Pencil
