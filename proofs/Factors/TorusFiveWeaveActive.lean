import TorusFiveWeaveSlice
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {i j k l : ZMod p}

theorem Feasible.duplicate (h : Feasible p (a+1) n z) (odd:2<p) :
    ∃ i j:F, j≠i ∧ root p z j=root p z i := by
  by_contra! no
  have inj : Function.Injective (root p z) := fun j i e => Classical.byContradiction (fun ne => no i j ne e)
  have size : (univ.image (root p z)).card=p := by
    rw [card_image_of_injective _ inj,card_univ,ZMod.card]
  rcases h.digit_range odd with ⟨_,cnt⟩|cnt <;> omega

theorem DistinctRows.nonquiet (ha:1<a) (D : DistinctRows p a z)
    (h : Feasible p (a+1) (heightIndex p a+3) z) (odd:2<p) :
    ¬Quiet p (a+1) z := by
  intro q
  obtain ⟨u,v,ne,e⟩ := (h.cut q).duplicate odd
  apply D.earlier ha h ne
  rw [←residue (cut_lip h.lip q) v 0,←residue (cut_lip h.lip q) u 0,
    ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at e
  have pos := Nat.pow_pos (prime p).pos (n:=a)
  rw [Int.modEq_iff_dvd,cut_diff h.lip q (put_lt v pos) (put_lt u pos),sq]
  exact mul_dvd_mul_left _ e

theorem DistinctRows.active (ha:1<a) (D : DistinctRows p a z)
    (h : Feasible p (a+1) (heightIndex p a+3) z) (odd:2<p) :
    Active (root p z) := by
  by_contra flat
  apply D.nonquiet ha h odd
  apply all_quiet h.lip flat
  intro i
  obtain ⟨j,ji⟩ := exists_ne i
  have same : root p z j=root p z i := by by_contra v;exact flat ⟨j,i,v⟩
  obtain ⟨c,nc,s⟩ := D.sep ha h ji same
  obtain ⟨r,ar⟩ := s.absent h ji nc
  exact prefix_quiet (Lip.sub h.lip i) (s.initial h.lip) ar

#print axioms DistinctRows.active
end Torus.Pencil
