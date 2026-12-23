import TorusFiveAxleTarget
import TorusFiveAxleSurject
import TorusFiveAxleBalance
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

variable {R S:ZMod 2} (h:Origin a n z f A i l R S)
include h

theorem Origin.avoids : Avoids (a+2) (child z l) (barred i l R z) := by
  intro x hx y hy t ht p e
  choose T lt odd vote residue using fun j:Fin (2^(a+1)) => h.hit hx j.isLt
  have inj : Function.Injective T := by
    intro v w eq
    have r := vote w
    rw [←eq] at r
    have d := partner.same h.ok (put_lt l hx) (odd v)
      (put_lt i (put_lt R v.isLt)) (put_lt i (put_lt R w.isLt)) (vote v) r
    apply Fin.ext
    unfold put at d
    omega
  obtain ⟨j,fj⟩:=full_residue lt residue inj e
  have d := partner.same h.ok (put_lt l hx) ht (put_lt i (put_lt R j.isLt))
    (put_lt l hy) (partner.move_slope (vote j) fj) (partner.up h.ok.lip p)
  apply h.li
  have r := congrArg (fun v:ℕ => (v:ZMod 2)) d.symm
  simpa only [put_cast] using r

theorem Origin.impossible : False := by
  apply Lock.impossible (a:=a) (n:=n) (z:=child z l) (u:=barred i l R z)
  exact ⟨h.ok.subtree l,h.single,h.mid,fun _ e => h.odd e,h.avoids,
    fun _ e _ g same => (h.pair e g same).mpr,
    fun _ e _ g same => (h.eqcost e g).trans (h.pair e g same).symm⟩

#print axioms Origin.avoids
#print axioms Origin.impossible
end Torus.Pencil
