import TorusFiveFlipSmall
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem Feasible.last_flip (ha:2≤a) (h:Feasible 2 (a+2) (2*(a+2)-1) z) :
    ¬Prefix 2 (a+2) a z := by
  intro b
  let w (x:ℕ) := z x + (2:ℤ)^a*x
  have shift (x y:ℕ) : w y-w x-(z y-z x)=2^a*((y:ℤ)-x) := by unfold w;ring
  have q (j x y:ℕ) (g:(2:ℤ)^j∣z y-z x) (v:(2:ℤ)^j∣2^a*((y:ℤ)-x)) :
      (2:ℤ)^j∣w y-w x := by rw [←shift] at v;exact (dvd_sub_left g).mp v
  have hv : Feasible 2 (a+2) (2*(a+2)-1) w := by
    refine ⟨?_,tilt_free (d:=a) h.free (by omega)⟩
    intro j x y e
    exact q j x y (h.lip e) (dvd_mul_of_dvd_right e _)
  have bw : Prefix 2 (a+2) a w :=
    fun x hx y hy => q a x y (b x hx y hy) (dvd_mul_right _ _)
  obtain ⟨S,hs,c⟩ := h.last_pair b
  obtain ⟨T,ht,d⟩ := hv.last_pair bw
  have size := (card_union_le S T).trans (show S.card+T.card≤4 by omega)
  obtain ⟨x,hx,u⟩ := miss_four size 0
  obtain ⟨y,hy,v⟩ := miss_four size 1
  simp only [mem_union,not_or] at u v
  have high : 16≤2^(a+2) := Nat.pow_le_pow_right (by decide:0<2) (show 4≤a+2 by omega)
  have rx : 2*x+0<2^(a+2) := by omega
  have ry : 2*y+1<2^(a+2) := by omega
  have e := dvd_sub (d _ rx _ ry u.2 v.2) (c _ rx _ ry u.1 v.1)
  rw [shift,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (by decide:(2:ℤ)≠0))] at e
  omega

#print axioms Feasible.last_flip
end Torus.Pencil
