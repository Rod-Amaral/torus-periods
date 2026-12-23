import TorusFiveArborOrbitRayCombine
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k u v d n : ℕ} {I J : Type}
local notation "F" => ZMod 3
open Digits Duplex

theorem allot (q r s:ℕ) (H:u≤q+r+s):
    ∃A:Fin 3→ℕ, (∑i,A i)=u ∧ A 0≤q ∧ A 1≤r ∧ A 2≤s:=by
  refine ⟨![min u q,min (u-q) r,u-q-r],?_⟩
  simp [Fin.sum_univ_three]
  omega

theorem distribute {R:ℕ} (X:3∣R) (H:u≤3*R) (S:3*v≤10*(3*R-u)):
    ∃A B:Fin 3→ℕ, (∑i,A i)=u ∧ (∑i,B i)=v ∧
      ∀i,A i≤R ∧ 3*B i≤10*(R-A i):=by
  let A:Fin 3→ℕ:=![min u R,min (u-R) R,u-R-R]
  have C:(∑i,A i)=u:=by simp [A,Fin.sum_univ_three];omega
  have P:∀i,A i≤R:=by
    intro i
    fin_cases i <;> simp [A]
    omega
  let Q (i:Fin 3):=10*(R-A i)/3
  have K:v≤Q 0+Q 1+Q 2:=by
    simp [Q,A]
    omega
  obtain ⟨B,W,Y,Z,T⟩:=allot _ _ _ K
  refine ⟨A,B,C,W,fun i=>⟨P i,?_⟩⟩
  have D:∀j:Fin 3,B j≤Q j:=by
    intro j
    fin_cases j
    · exact Y
    · exact Z
    exact T
  have G:=D i
  unfold Q at G
  omega

theorem construct (H:u≤3^b) (S:3*v≤10*(3^b-u)):Form b (u+v) (3*u+2*v):=by
  induction b generalizing u v with
  | zero=>exact ordinary (d:=1-u) (by omega) (by omega)
  | succ b ih=>
    by_cases J:b=0
    · subst b
      by_cases W:u=0
      · subst u
        simp only [zero_add,mul_zero]
        exact specials (t:=v) (by omega)
      exact ordinary (d:=3-u) (by omega) (by omega)
    rw [pow_succ'] at H S
    obtain ⟨A,B,C,D,G⟩:=distribute (by simpa only [pow_one] using (pow_dvd_pow 3 (by omega:1≤b))) H S
    have L:=combine (b:=b) (fun i=>A i+B i) (fun i=>3*A i+2*B i)
      (fun i=>ih (G i).1 (G i).2)
    rwa [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,C,D] at L

end Torus.Near.Trit
