import TorusFiveArborOrbitRayGoldFrame
namespace Torus.Duplex.Gold
open Finset
open scoped Classical
variable {q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {a x:ZMod q}

theorem order_twenty (D:x^2+1=a*x) (H:a^2=a+1):x^5= -1:=by
  have P:x^4-x^3+x^2-x+1=0:=by
    linear_combination (x^2+1+a*x-x)*D + x^2*H
  linear_combination (x+1)*P

theorem order_ten (D:x^2+1=a*x) (H:a^2=1-a):x^5=1:=by
  have P:x^4+x^3+x^2+x+1=0:=by
    linear_combination (x^2+1+a*x+x)*D + x^2*H
  linear_combination (x-1)*P

variable (f:Frame q)

theorem Frame.order {j:J} (H:j≠0) (D:x^2+1=(pose j).a.atRoot f.w*x):
    x^60=1:=by
  rcases f.trace H with E|E|E|E <;> rw [E] at D
  · have U:x^2= -1:=by linear_combination D
    rw [show 60=2*30 by decide,pow_mul,U]
    norm_num
  · have U:x^3= -1:=by linear_combination (x+1)*D
    rw [show 60=3*20 by decide,pow_mul,U]
    norm_num
  · rw [show 60=5*12 by decide,pow_mul,order_twenty D f.golden]
    norm_num
  rw [show 60=5*12 by decide,pow_mul,order_ten D (by linear_combination f.golden),one_pow]

theorem Frame.no_eigen {j:J} (H:j≠0) (x:F):
    x^2+1≠(pose j).a.atRoot f.w*x:=by
  intro D
  have T:=f.order H D
  have U:=f.residue
  have L:x^2=1:=by
    calc
      _=x^q*x:=by rw [ZMod.pow_card,sq]
      _=x^(q+1):=by rw [pow_succ]
      _=1:=by rw [show q+1=60*(q/60+1) by omega,pow_mul,T,one_pow]
  have B:(pose j).a.atRoot f.w^2=4:=by
    rw [L] at D
    generalize (pose j).a.atRoot f.w=u at D ⊢
    linear_combination -(2+u*x)*D-u^2*L
  have N:(3:F)≠0:=by simpa using nz U (n:=3) (by decide) (by decide)
  have M:(5:F)≠0:=by simpa using nz U (n:=5) (by decide) (by decide)
  rcases f.trace H with E|E|E|E <;> rw [E] at B
  · exact f.four (by linear_combination -B)
  · exact N (by linear_combination -B)
  · apply M
    have V:f.w=3:=by linear_combination B-f.golden
    linear_combination f.golden-(f.w+2)*V
  apply M
  have V:f.w= -2:=by linear_combination f.golden-B
  linear_combination f.golden-(f.w-3)*V

end Torus.Duplex.Gold
