import TorusFiveArborOrbitRayBrookLens
namespace Torus.Duplex.Ridge.Brook
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


def word (g:G q) (p:F×F×F):G q:=trn p.1*conj g (trn p.2.1)*trn p.2.2

theorem normal (N:act g none≠none):
    ∃a b:F,b≠0 ∧ ∀x y z,word g (x,y,z)=bend (x+a) (y*b) (z-a):=by
  cases E:act g none with
  | none=>exact False.elim (N E)
  | some a=>
    let f:=mirror q*trn (-a)*g
    have H:fixes f:=by simp [fixes,f,act_mul,E,invert]
    have J:g=trn a*mirror q*f:=by
      have W:mirror q*mirror q=1:=by rw [←mirror_inv];exact inv_mul_cancel _
      have U:trn a*trn (-a)=1:=by rw [trn_mul,add_neg_cancel,trn_zero]
      unfold f
      simp only [mul_assoc]
      rw [←mul_assoc (mirror q),W,one_mul,←mul_assoc,U,one_mul]
    refine ⟨a,Rivulet.slope f,H.ne,?_⟩
    intro x y z
    unfold word conj bend
    rw [J,←trn_mul,sub_eq_add_neg,←trn_mul,←trn_conj H,mul_inv_rev (trn a*mirror q) f,
      mul_inv_rev (trn a) (mirror q),mirror_inv,trn_inv]
    simp only [mul_assoc]
    rw [trn_mul,trn_mul,add_comm (-a)]

theorem word_eq {x' y' z':F} (A:act g none≠none) (N:y≠0) (M:y'≠0)
    (E:word g (x,y,z)=word g (x',y',z')):
    y=y' ∨ y= -y':=by
  obtain ⟨a,b,B,C⟩:=normal A
  rw [C,C] at E
  rcases bend_eq (mul_ne_zero N B) (mul_ne_zero M B) E with K|K
  · exact Or.inl (mul_right_cancel₀ B K)
  exact Or.inr (mul_right_cancel₀ B (by rw [neg_mul];exact K))

theorem word_injective {x' z':F} (A:act g none≠none) (N:y≠0)
    (E:word g (x,y,z)=word g (x',y,z')):x=x' ∧ z=z':=by
  obtain ⟨a,b,B,C⟩:=normal A
  rw [C,C] at E
  have H:=congrArg (fun f=>act f none) E
  simp only [bend_top (mul_ne_zero N B),Option.some.injEq,add_right_inj,add_left_inj] at H
  subst x'
  unfold bend at E
  exact ⟨rfl,sub_left_inj.mp (trn_inj (mul_left_cancel E))⟩

end
end Torus.Duplex.Ridge.Brook
