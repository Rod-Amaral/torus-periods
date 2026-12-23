import TorusFiveArborChordCode
namespace Torus.Compression.Repair
open Finset
open scoped Classical
namespace Chord
variable {n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {i j k l:Fin n}
variable {G:Finset (Fin n × Fin n)}
variable {x y z:Idx G} {e:↥G} {L:Idx G→ZMod p}

def point (p q:ℕ) (G:Finset (Fin n × Fin n)) (x:Idx G):Point:=
  ((p:ℤ)*code G x+Sum.elim (fun _=>0) (fun _=>(q:ℤ)) x,(p:ℤ)*(code G x)^3)

theorem cubic {a b c:ZMod q} (A:a≠b) (B:a≠c) (C:b≠c):
    (b-a)*(c^3-a^3)=(b^3-a^3)*(c-a) ↔ a+b+c=0:=by
  have K:(b-a)*(c^3-a^3)-(b^3-a^3)*(c-a)=(b-a)*(c-a)*(c-b)*(a+b+c):=by ring
  rw [←sub_eq_zero,K,mul_eq_zero]
  have N:=(mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr A.symm)
    (sub_ne_zero.mpr B.symm)) (sub_ne_zero.mpr C.symm))
  exact or_iff_right N

theorem nz (D:p≠q):(p:ZMod q)≠0:=by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro H
  have X:=(Nat.prime_dvd_prime_iff_eq (Fact.out:q.Prime) (Fact.out:p.Prime)).mp H
  exact D X.symm

theorem first (p q:ℕ) (x:Idx G):((point p q G x).1:ZMod q)=(p:ZMod q)*code G x:=by
  cases x <;>simp [point]

theorem on_cubic (D:p≠q) (H:Ordered G) (K:Big n q) (I:x≠y) (J:x≠z) (M:y≠z):
    Line q q (point p q G x) (point p q G y) (point p q G z) ↔
      code G x+code G y+code G z=0:=by
  have N:=(nz D)
  have V (x:Idx G):((point p q G x).2:ZMod q)=(p:ZMod q)*(code G x:ZMod q)^3:=by simp [point]
  have Z:Function.Injective (fun i:Idx G=>(code G i:ZMod q)):=distinct H K
  rw [plane_line (Fact.out:q.Prime),first,first,first,V,V,V,←mul_sub,←mul_sub,←mul_sub,←mul_sub,
    mul_mul_mul_comm,mul_mul_mul_comm (p:ZMod q) ((_ : ZMod q)^3-_^3),
    mul_right_inj' (mul_ne_zero N N),cubic (fun E=>I (Z E)) (fun E=>J (Z E)) (fun E=>M (Z E)),zero K]

end Chord

end Torus.Compression.Repair
