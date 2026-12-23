import TorusFiveShapeSlots
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

variable (B:Frame a) (e:Fin 2)

theorem Frame.lip : Lip 2 (B.ordinate e) := by
  intro j x y h
  by_cases le:a≤j
  · have eq : x%2^a=y%2^a := mod_nat.mp ((pow_dvd_pow _ le).trans h)
    simp [ordinate,atXY,eq]
  have d : (2:ℤ)^j∣((B.g (B.atXY e x)).1.val:ℤ)-y := by
    rw [B.horiz]
    apply (mod_nat (p:=2) (k:=j)).mpr
    exact (mod_nat.mp h).symm.trans ((Nat.mod_modEq x (2^a)).symm.of_dvd
      (pow_dvd_pow _ (by omega:j≤a)))
  obtain ⟨i,dx,dy⟩:=Shear.match_row (a:=a) Nat.prime_two B.ok (B.atXY e x) y (by omega:j<a) d
  have sx : (B.g i).1.val=y%2^a := by
    have d : (2:ℤ)^a ∣ ((B.g i).1.val:ℤ)-y := dx
    exact (Nat.mod_eq_of_lt (B.g i).1.isLt).symm.trans (Eq.symm (mod_nat.mp d))
  have sy : (B.g i).2.val%2=e.val := by
    have b : (2:ℤ) ∣ ((B.g i).2.val:ℤ)-(B.g (B.atXY e x)).2.val :=
      (dvd_pow_self _ (Nat.succ_ne_zero j)).trans dy
    have := B.vert e x
    omega
  have r : i=B.atXY e y := by
    apply (slot_bij (by omega) B.ok).1
    change slot (B.g i)=slot (B.g (B.loc _))
    rw [B.at_loc]
    exact Prod.ext (Fin.ext sy) (Fin.ext sx)
  subst i
  change (2:ℤ)^(j+1)∣((B.g (B.atXY e y)).2.val:ℤ)-(B.g (B.atXY e x)).2.val at dy
  rw [B.rejoin,B.rejoin,add_sub_add_left_eq_sub,←mul_sub,pow_succ',
    mul_dvd_mul_iff_left (by decide:(2:ℤ)≠0)] at dy
  exact dy

theorem Frame.no_three : Free 2 a (2^(2*a-1)) (B.ordinate e) := by
  have inj {x y:ℕ} (hx:x<2^a) (hy:y<2^a) (ne:x≠y) : B.atXY e x≠B.atXY e y := by
    intro g
    have u:=B.horiz e x
    rw [g,B.horiz,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hx] at u
    exact ne u.symm
  intro x hx y hy k hk xy xk yk h
  apply B.ok _ _ _ (inj hx hy xy) (inj hx hk xk) (inj hy hk yk)
  simp only [Function.comp_apply,reprPoint,B.horiz,B.rejoin,Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hk,Line,add_sub_add_left_eq_sub]
  exact h

def Frame.layers (ha:0<a) : Layers a := fun e => by
  refine ⟨B.ordinate e,?_,?_,B.lip e,B.no_three e⟩
  · intro x
    simp [ordinate,atXY]
  intro x
  have h:=(B.g (B.atXY e x)).2.isLt
  have v:=(B.rejoin e x)
  conv at h => rhs;rw [show 2*a-1=2*a-2+1 by omega,pow_succ']
  have u:((B.g (B.atXY e x)).2.val:ℤ)<2*(2:ℤ)^(2*a-2):=by exact_mod_cast h
  omega

#print axioms Frame.lip
#print axioms Frame.no_three
#print axioms Frame.layers
end Torus.Dyadic
