import TorusFivePeakTint
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d k:ℕ} {i l A:ZMod p} {f:ℕ→ZMod p}

def RoomAt (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (f:ℕ→ZMod p) (A:ZMod p) :=
  ∃ r:ZMod p, r≠0 ∧ ∀ x<p^(a+1), f x=A → load (a+1) d r z x<p^a

theorem RoomAt.down (w:RoomAt p (a+1) d z f A) (lip:Lip p z) (i:F) :
    RoomAt p a d (child z i) (f ∘ put i) A := by
  obtain ⟨r,nr,free⟩ := w
  refine ⟨r,nr,?_⟩
  intro x hx c
  have t := free _ (put_lt i hx) c
  rw [load_step lip,pow_succ'] at t
  exact Nat.lt_of_mul_lt_mul_left ((Nat.le_add_left _ _).trans_lt t)

theorem RoomAt.fill (w:RoomAt p a d z f A) (all:∀ x<p^(a+1), f x=A) :
    Room p a d z := by
  obtain ⟨r,nr,free⟩ := w
  exact ⟨r,nr,fun x hx => free _ hx (all _ hx)⟩

theorem Tint.open_at (v:Tint p (a+2) d z f) (h:Feasible p (a+2) n z)
    (li:l≠i) {y:ℕ} (hy:y<p^(a+1)) (ne:f (put l y)≠A) :
    RoomAt p a d (child z i) (f ∘ put i) A := by
  let r:F := (f (put l y)-A)/(l-i)
  have nr : r≠0 := div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr li)
  refine ⟨r,nr,?_⟩
  intro x hx c
  have g : 0<cross (a+1) d r z i x := by
    by_contra! no
    apply no_match li hy (Nat.eq_zero_of_le_zero no)
    unfold matchAt
    rw [show 0+1+d=d+1 by omega,mul_assoc]
    apply (v _ (put_lt i hx) _ (put_lt l hy)).trans
    rw [pow_succ]
    apply Int.ModEq.mul_left'
    rw [←ZMod.intCast_eq_intCast_iff]
    change f (put i x)=A at c
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,ZMod.natCast_zmod_val,c]
    exact (div_mul_cancel₀ _ (sub_ne_zero.mpr li)).symm
  have b := load_any (d:=d) h.free (put_lt i hx) nr
  rw [load_step h.lip,pow_succ'] at b
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  omega

#print axioms Tint.open_at
end Torus.Pencil
