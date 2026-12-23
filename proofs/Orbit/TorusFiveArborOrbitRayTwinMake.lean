import TorusFiveArborOrbitRayTwinJoin
namespace Torus.Near.Trit.Twin
open Digits Duplex Finset Ovals
open scoped Classical
variable {a b d m n k p q t j r l i h c s u v x y z N:ℕ} {I J:Type}
local notation "F" => ZMod 3


theorem allot_more {R:ℕ} (X:3∣R ∨ R=1 ∧ 0<u) (H:u≤3*R) (S:3*v≤10*(3*R-u)):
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


theorem construct (H:u≤3^b) (S:3*v≤10*(3^b-u)):Panel b (u+v) (6*u+4*v):=by
  induction b generalizing u v with
  | zero=>
    by_cases J:u=0
    · subst u
      simpa using three (v:=v) (by omega)
    rw [show v=0 by omega,show u=1 by omega]
    exact full
  | succ b ih=>
    by_cases J:b=0 ∧ u=0
    · obtain ⟨rfl,rfl⟩:=J
      simpa using specials (t:=v) (by omega)
    rw [pow_succ'] at H S
    have X:3∣3^b ∨ 3^b=1 ∧ 0<u:=by
      by_cases W:b=0
      · right;subst b;exact ⟨rfl,by omega⟩
      left;simpa only [pow_one] using (pow_dvd_pow 3 (by omega:1≤b))
    obtain ⟨A,B,C,D,G⟩:=allot_more X H S
    have L:=combine (b:=b) (fun i=>A i+B i) (fun i=>6*A i+4*B i)
      (fun i=>ih (G i).1 (G i).2)
    rwa [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,C,D] at L

theorem reach (H:3*t≤10*3^b):Panel b t (2*limit b t):=by
  by_cases K:t≤3^b
  · have L:=construct (b:=b) (v:=0) K (by omega)
    rw [show limit b t=3*t by unfold limit;omega]
    simpa [show 2*(3*t)=6*t by ring] using L
  let u:=(10*3^b-3*t)/7
  let v:=t-u
  have A:u+v=t:=by unfold v u;omega
  have B:6*u+4*v=2*limit b t:=by unfold v u limit;omega
  have L:=construct (b:=b) (u:=u) (v:=v) (by unfold u;omega) (by unfold v u;omega)
  rwa [A,B] at L

end Torus.Near.Trit.Twin
