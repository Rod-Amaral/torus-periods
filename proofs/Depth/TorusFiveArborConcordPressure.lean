import TorusFiveArborConcordMatch
namespace Torus.Pencil.Arbor.Depth
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r A B:ZMod p} {f g:ℕ→ZMod p}
local notation "F" => ZMod p

theorem Paint.count (v:Paint p a d z i l f g) (hx:x<p^a)
    (fA:f x=A) (li:l≠i) (rel:B-A=r*(l-i)) :
    groupSize p a g B ≤ mass p a d z i x r l := by
  unfold mass
  rw [←card_filter]
  apply card_le_card
  intro y hy
  obtain ⟨hy,c⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hy,li,?_⟩
  rw [matchAt,show 0+1+d=d+1 by omega,mul_assoc]
  apply (v x hx y (mem_range.mp hy)).trans
  rw [pow_succ]
  apply Int.ModEq.mul_left'
  rw [←ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val,c,fA]
  exact rel

theorem Paint.cutoff (v:Paint p (a+1) d z i l f g) (H:Feasible p (a+2) n z)
    (li:l≠i) (ne:B≠A) :
    ∃r:F,r≠0 ∧ ∀x<p^(a+1),f x=A →
      groupSize p (a+1) g B + p*load (a+1) d r (child z i) x ≤ p^(a+1):=by
  let r:=(B-A)/(l-i)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  refine ⟨r,R,?_⟩
  intro x hx E
  have K:=v.count hx E li (show B-A=r*(l-i) from (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm)
  have Y:mass p (a+1) d z i x r l≤cross (a+1) d r z i x:=
    single_le_sum (f:=mass p (a+1) d z i x r) (fun _ _=>Nat.zero_le _) (mem_univ l)
  have L:=load_any (d:=d) H.free (put_lt i hx) R
  rw [load_step H.lip] at L
  omega

theorem Paint.space (v:Paint p (a+1) d z i l f g) (H:Feasible p (a+2) n z)
    (li:l≠i) (ne:B≠A) (E:Present p (a+1) g B):RoomAt p a d (child z i) f A:=by
  obtain ⟨r,R,U⟩:=v.cutoff H li ne
  refine ⟨r,R,?_⟩
  intro x hx K
  have L:=U x hx K
  have M:0<groupSize p (a+1) g B:=by
    obtain ⟨y,Y,T⟩:=E
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,T⟩⟩
  rw [pow_succ'] at L
  exact Nat.lt_of_mul_lt_mul_left (a:=p) (by omega)

theorem Paint.empty (v:Paint p (a+1) (t+1) z i l f g) (H:Feasible p (a+2) n z)
    (li:l≠i) (ne:B≠A) (E:Solid p (a+1) g B):
    ∃r:F,r≠0 ∧ Blank p a (t+1) (child z i) f A r:=by
  obtain ⟨r,R,U⟩:=v.cutoff H li ne
  refine ⟨r,R,⟨?_,?_⟩⟩
  · intro x hx y hy cx cy
    exact ((v.tint H.lip).diff hx hy).mp (cx.trans cy.symm)
  intro x hx K
  have L:=U x hx K
  rw [solidTotal E] at L
  exact (mul_eq_zero.mp (show p*load (a+1) (t+1) r (child z i) x=0 by omega)).resolve_left
    (prime p).ne_zero
end Torus.Pencil.Arbor.Depth
