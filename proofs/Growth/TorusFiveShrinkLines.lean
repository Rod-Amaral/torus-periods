import TorusFiveTailFour
namespace Torus.Pencil.Ternary
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
open Torus.Pencil.Trio.Deeper
variable {u v w:ℕ→ℤ} {m:ℕ}


def columns (m n:ℕ) (w:ℕ→ℤ) :=
  ∀i<m,∀j<m,∀k<m,i≠j→i≠k→j≠k→¬Line m n ((i:ℤ),w i) ((j:ℤ),w j) ((k:ℤ),w k)

theorem scale_columns {b:ℕ} (hb:0<b) {c:ℤ}
    (eq:∀i<m,z i=c+(b:ℤ)*w i) : columns m (b*n) z ↔ columns m n w:=by
  constructor
  · intro h i hi j hj k hk ij ik jk L
    obtain ⟨r,s,t,u,e,f,g,l⟩:=L
    apply h i hi j hj k hk ij ik jk
    refine ⟨r,s,t,b*u,e,?_,g,?_⟩
    · simp only [eq i hi,eq j hj,add_sub_add_left_eq_sub,←mul_sub,Nat.cast_mul]
      rw [mul_left_comm r]
      exact f.mul_left'
    simp only [eq i hi,eq k hk,add_sub_add_left_eq_sub,←mul_sub,Nat.cast_mul]
    rw [mul_left_comm s]
    exact l.mul_left'
  intro h i hi j hj k hk ij ik jk L
  apply h i hi j hj k hk ij ik jk
  apply Digits.Flat.line
  apply Digits.shrink (u:=1) (v:=(b:ℤ)) (A:=((i:ℤ),z i)) (B:=((j:ℤ),z j)) (C:=((k:ℤ),z k))
    one_ne_zero (Int.natCast_ne_zero.mpr hb.ne')
  · obtain ⟨r,s,t,u,e,f,g,l⟩:=L
    rw [one_mul,←Nat.cast_mul]
    exact ⟨r*t,r*u,s*t,s*u,e.symm,f.symm,g.symm,l.symm,by ring⟩
  · simp
  · simp [eq i hi,eq j hj,mul_sub]
  · simp
  simp [eq i hi,eq k hk,mul_sub]

theorem compression {q:ℕ} {c:ℤ} (e:∀x<3^a,z x=c+(3:ℤ)^q*w x):
    Free 3 a (3^(q+1+n)) z ↔ columns (3^a) (3^n) w:=by
  rw [pow_add]
  apply scale_columns (z:=fun x=>3*z x) (c:=3*c) (by positivity)
  intro x hx
  rw [e x hx,Nat.cast_pow,Nat.cast_ofNat,pow_succ']
  ring

#print axioms compression

end Torus.Pencil.Ternary
