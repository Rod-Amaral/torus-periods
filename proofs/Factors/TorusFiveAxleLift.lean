import TorusFiveAxleCode
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

theorem partner.up (lip:Lip 2 z) (v:partner 2 a 1 t (child z i) x y) :
    partner 2 (a+1) 1 t z (put i x) (put i y) := by
  refine ⟨?_,?_⟩
  · intro e
    unfold put at e
    exact v.1 (by omega)
  rw [fits,dy lip,dx,pow_succ' _ (a+1),mul_left_comm _ (↑(2:ℕ):ℤ) ((y:ℤ)-x)]
  exact v.2.mul_left'

theorem Avoids.down (v:Avoids (a+1) z u) (lip:Lip 2 z) (i:ZMod 2) :
    Avoids a (child z i) (u ∘ put i) := by
  intro x hx y hy t ht p
  exact v _ (put_lt i hx) _ (put_lt i hy) _ ht (partner.up lip p)

theorem SameCost.down (lip:Lip 2 z)
    (s:SameCost (a+1) z (put i x) (put i y))
    (sub:(2:ℤ)^(a+1)∣(cross (a+1) 2 bit z i y:ℤ)-cross (a+1) 2 bit z i x) :
    SameCost a (child z i) x y := by
  rw [SameCost,load_step lip,load_step lip] at s
  have g:=dvd_sub s sub
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at g
  rw [show ∀ A B C D:ℤ,A+2*B-(C+2*D)-(A-C)=2*(B-D) from by intros;ring,pow_succ'] at g
  exact Int.dvd_of_mul_dvd_mul_left (by decide:(2:ℤ)≠0) g

#print axioms Avoids.down
#print axioms SameCost.down
end Torus.Pencil
