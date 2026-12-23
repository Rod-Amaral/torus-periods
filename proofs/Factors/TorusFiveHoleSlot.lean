import TorusFiveHoleShield
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y:ℕ} {r i:ZMod p} {S:Finset (ℕ × ZMod p)}
variable {l:ZMod p}

theorem Feasible.busy (h:Feasible p (a+1) n z) (act:Active (root p z)) (nr:r≠0) :
    ∃ y<p^(a+1),load (a+1) 0 r z y=p^a := by
  obtain ⟨i,j,hj,e⟩ := all_slopes act (injective h.lip (limited h.free)) nr
  have ji : j≠i := by rintro rfl;exact (mem_filter.mp hj).2 rfl
  have ray : j∈rays (root p z) i r := (ray_mem ji).mpr e
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  refine ⟨put i 0,put_lt i pos,le_antisymm (load_any h.free (put_lt i pos) nr) ?_⟩
  rw [unit_step h.lip]
  exact (Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨j,ray⟩)).trans (Nat.le_add_right _ _)

theorem missing_unit (li:l≠i) (eq:root p z l=root p z i) :
    ∃ r∈units p, (rays (root p z) i r).card=0 := by
  by_contra! no
  have h := sum_le_sum (s:=units p) (f:=fun _ => 1)
    (g:=fun r => (rays (root p z) i r).card)
    (fun r hr => Nat.one_le_iff_ne_zero.mpr (no r hr))
  rw [ray_total,sum_const,units_card,smul_eq_mul,mul_one] at h
  have t : outside (root p z) i ⊆ (univ.erase i).erase l := by
    intro x hx
    have ne := (mem_filter.mp hx).2
    exact mem_erase.mpr ⟨fun e => ne (e.symm ▸ eq),mem_erase.mpr
      ⟨fun e => ne (e ▸ rfl),mem_univ _⟩⟩
  have g := h.trans (card_le_card t)
  rw [card_erase_of_mem (mem_erase.mpr ⟨li,mem_univ l⟩),card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card] at g
  have := (prime p).two_le
  omega

theorem Feasible.slot (h:Feasible p (a+1) n z) (act:Active (root p z))
    (li:l≠i) (eq:root p z l=root p z i) :
    ∃ r:F, ∀ x<p^a, Shield p a 0 z (put i x) r := by
  obtain ⟨r,nr,zero⟩ := missing_unit li eq
  have ne := mem_units.mp nr
  obtain ⟨y,hy,g⟩ := h.busy act ne
  refine ⟨r,fun x hx => ⟨ne,?_,y,hy,by simp,g⟩⟩
  rw [unit_step h.lip,zero,(no_second h.lip h.free act i) x hx r nr]
  simp

theorem Shield.pos (g:Shield p a d z x r) (q:Quiet p (a+1) z) : 0<d := by
  obtain ⟨nr,_,y,hy,_,e⟩ := g
  by_contra! no
  rw [show d=0 by omega,q y hy r (mem_units.mpr nr)] at e
  exact (Nat.pow_pos (prime p).pos).ne' e.symm

#print axioms Feasible.slot
end Torus.Pencil
