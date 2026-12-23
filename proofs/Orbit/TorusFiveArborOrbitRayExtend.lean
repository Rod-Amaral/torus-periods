import TorusFiveArborOrbitRayCollapse
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}


def rolling (s:ℕ) (c w:ℕ→R):ℕ→R
  | i => if _h:i<s then w i else ∑j:Fin s,
    have _ : i - s + (j:ℕ) < i := by omega
    c j*rolling s c w (i-s+j)

theorem extend (E:∀j<d,w (j+s)=∑i∈range s,c i*w (j+i)):
    ∃v:ℕ→R,Follows s c v ∧ ∀j<s+d,v j=w j:=by
  let v:=rolling s c w
  have K:Follows s c v:=by
    intro a
    rw [sum_range]
    unfold v
    rw [rolling]
    simp
  refine ⟨v,K,?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih=>
    intro J
    by_cases H:j<s
    · unfold v;rw [rolling];simp [H]
    rw [←Nat.sub_add_cancel (le_of_not_gt H),K _,E _ (by omega)]
    apply sum_congr rfl
    intro i I
    have :=mem_range.mp I
    rw [ih _ (by omega) (by omega)]

def weight (w:ℕ→R) (u:R) (j:ℕ):=u^j*w j

def scaled (s:ℕ) (c:ℕ→R) (u:R) (j:ℕ):=c j*u^(s-j-1)

theorem weight_step {u:R} (S:0<s) (Q:∀j<d,u*w (j+s)=∑i∈range s,c i*w (j+i)):
    ∀j<d,weight w u (j+s)=∑i∈range s,scaled s c u i*weight w u (j+i):=by
  intro j J
  unfold weight scaled
  rw [show u^(j+s)=u^(j+s-1)*u by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤j+s)],mul_assoc,Q j J,Finset.mul_sum]
  apply sum_congr rfl
  intro i I
  have :=mem_range.mp I
  rw [show j+s-1=(s-i-1)+(j+i) by omega,pow_add]
  ring

def cross (w v:ℕ→R):ℕ→ℕ→R:=fun i j=>w i*v j

theorem weight_delta (w:ℕ→R) (u:R) (d a b:ℕ):
    delta (cross (weight w u) (weight w u)) d a b=
      u^(a+b+d)*delta (cross w w) d a b:=by
  induction d generalizing a b with
  | zero=>simp only [delta,cross,weight,pow_add,add_zero];ring
  | succ d ih=>
    rw [delta_step,ih,ih,delta_step,show a+(b+1)+d=a+b+(d+1) by omega,
      show a+1+b+d=a+b+(d+1) by omega,mul_sub]

theorem same_delta (K:∀i<s+d,w i=v i) (A:a<s) (B:b<s):
    delta (cross w w) d a b=delta (cross v v) d a b:=by
  induction d generalizing a b s with
  | zero=>rw [delta,delta,cross,cross,K a (by omega),K b (by omega)]
  | succ d ih=>
    have H {x y:ℕ}:=ih (a:=x) (b:=y) (s:=s+1) (by rw [show s+1+d=s+(d+1) by omega];exact K)
    rw [delta_step,delta_step,H (by omega:a<s+1) (by omega:b+1<s+1),
      H (by omega:a+1<s+1) (by omega:b<s+1)]

end
end Torus.OrbitRay
