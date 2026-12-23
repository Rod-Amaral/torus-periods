import TorusFiveArborDoubleSplit
namespace Torus.Projection.Box.TwoAxes
open Finset Torus.Shear Rigid
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {A B C:Axis ι} {u u₁:A.Play} {v v₁:B.Play} {x y:ℤ}

theorem peel_digit (P:p.Prime) (x y:ℤ) (a:ℕ):
    x≡y [ZMOD ↑(p^(a+1):ℕ)] ↔
      x%p=y%p ∧ x/p≡y/p [ZMOD ↑(p^a:ℕ)]:=by
  have E (R:x%p=y%p):y-x=(p:ℤ)*(y/p-x/p):=by
    have X:=Int.emod_add_mul_ediv x p
    have Y:=Int.emod_add_mul_ediv y p
    rw [R] at X
    rw [mul_sub]
    omega
  have V (R:x%p=y%p):x≡y [ZMOD ↑(p^(a+1):ℕ)] ↔ x/p≡y/p [ZMOD ↑(p^a:ℕ)]:=by
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,E R,pow_succ',Nat.cast_mul,
      Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr P.ne_zero)]
  constructor
  · intro H
    have R:x%p=y%p:=H.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_pow_self _ (Nat.succ_ne_zero a)))
    exact ⟨R,(V R).mp H⟩
  exact fun H=>(V H.1).mpr H.2

theorem append_mod (p a:ℕ) (x:ℤ) {u v:ℤ} (H:u≡v [ZMOD ↑(p^a:ℕ)]):
    x+p*u≡x+p*v [ZMOD ↑(p^(a+1):ℕ)]:=by
  rw [pow_succ',Nat.cast_mul]
  exact (H.mul_left' (c:=(p:ℤ))).add_left _

theorem Axis.append (A:Axis ι) (D:0<A.depth) (x:ℤ) (u:A.next.Play):
    ∃w:A.Play,∀i,A.hit w i ↔ A.key i=x%A.p ∧ A.next.hit u i:=by
  let g:=fun y:ℤ=>x%A.p+A.p*u.val (y/A.p)
  have K:A.depth=(A.depth-1)+1:=by omega
  have L:Local (A.p^A.depth) g:=by
    intro l V t s H
    obtain ⟨j,J,rfl⟩:=(Nat.dvd_prime_pow A.prime).mp V
    cases j with
    | zero=>simp [Int.modEq_iff_dvd]
    | succ j=>
      have R:(A.next.p^j)∣A.next.p^A.next.depth:=pow_dvd_pow _ (show j≤A.depth-1 by omega)
      exact append_mod _ _ _ (u.property _ R _ _ ((peel_digit A.prime t s j).mp H).2)
  refine ⟨⟨g,L⟩,fun i=>?_⟩
  have T:0<(A.p:ℤ):=by exact_mod_cast A.prime.pos
  have E:=peel_digit A.prime (A.col i) (g (A.row i)) (A.depth-1)
  rw [←K] at E
  have B:x%A.p/(A.p:ℤ)=0:=Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ T.ne') (Int.emod_lt_of_pos _ T)
  rw [Axis.hit]
  dsimp only
  rw [E]
  simp only [g,Int.add_mul_emod_self_left,Int.emod_emod,Int.add_mul_ediv_left _ _ T.ne',
    B,zero_add]
  rfl

#print axioms Axis.append

end Torus.Projection.Box.TwoAxes
