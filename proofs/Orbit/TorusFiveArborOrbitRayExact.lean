import TorusFiveArborOrbitRayCreate
namespace Torus.Near.Trit
open Finset Tall
open scoped Classical
variable {b t p N k u v d n : ℕ} {I J : Type}
local notation "F" => ZMod 3
open Digits Duplex

def limit (b t:ℕ):=min (3*t) ((11*t+10*3^b)/7)

theorem Form.ceiling (H:Form b t N):N≤limit b t:=by
  have E:=H.upper
  obtain ⟨_,w,B⟩:=H
  have K:=B.count
  rw [card_univ,Fintype.card_fin] at K
  have T:=pairs_le univ w
  have D:=cards univ w
  unfold limit
  omega

theorem reach (H:3*t≤10*3^b):Form b t (limit b t):=by
  by_cases K:t≤3^b
  · have L:=construct (b:=b) (v:=0) K (by omega)
    rw [show limit b t=3*t by unfold limit;omega]
    simpa using L
  let u:=(10*3^b-3*t)/7
  let v:=t-u
  have A:u+v=t:=by unfold v u;omega
  have B:3*u+2*v=limit b t:=by unfold v u limit;omega
  have L:=construct (b:=b) (u:=u) (v:=v) (by unfold u;omega) (by unfold v u;omega)
  rwa [A,B] at L

theorem form_iff (H:3*t≤10*3^b):Form b t N ↔ N≤limit b t:=by
  refine ⟨Form.ceiling,fun E=>?_⟩
  obtain ⟨f,w,B⟩:=reach H
  exact form f w (by simpa using E) (by simp)
    (fun i j=>B.sep i (mem_univ _) j (mem_univ _))
    (fun i j l=>B.safe i (mem_univ _) j (mem_univ _) l (mem_univ _))

theorem transfer {r s:ℕ} (X:0<r) (Y:0<s) (C:Nat.Coprime 3 (r*s))
    (H:3*tau r s≤10*3^b):
    limit b (tau r s)≤tau (3*r) (3^(b+1)*s):=
  (reach H).paint.move (by decide) X Y (C.mul_left (C.pow_left _))

theorem prime_lower (P:p.Prime) (M:3<p) (H:3*(p+1)≤10*3^b):
    limit b (p+1)≤tau (3*p) (3^(b+1)*p):=by
  have C:Nat.Coprime 3 p:=(Nat.coprime_primes Nat.prime_three P).mpr (by omega)
  have E:=plane p P (by omega)
  rw [←E] at H ⊢
  exact transfer P.pos P.pos (C.mul_right C) H

end Torus.Near.Trit
