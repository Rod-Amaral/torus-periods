import TorusFiveArborChainRepeat
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

def translate (p d:ℕ) (s:ZMod p) (z:ℕ→ℤ) (x:ℕ):ℤ:=z x-(p:ℤ)^d*s.val*x

omit [Fact p.Prime] in
theorem shear (H:Feasible p a (a+d+1) z) (s:ZMod p):
    Feasible p a (a+d+1) (translate p d s z):=by
  constructor
  · intro j x y D
    unfold translate
    rw [sub_sub_sub_comm,←mul_sub]
    exact dvd_sub (H.lip D) (dvd_mul_of_dvd_right D _)
  intro i hi j hj k hk ij ik jk
  rintro ⟨r,l,t,u,rx,ry,sx,sy⟩
  have undo (x:ℕ) (b:ℤ) (hx:(x:ℤ)-i ≡ b*t [ZMOD (p^a:ℕ)])
      (hy:(p:ℤ)*(translate p d s z x)-p*(translate p d s z i) ≡ b*u [ZMOD (p^(a+d+1):ℕ)]):
      (p:ℤ)*z x-p*z i ≡ b*(u+p^(d+1)*s.val*t) [ZMOD (p^(a+d+1):ℕ)]:=by
    have e:(p:ℤ)^(d+1)*(x-i) ≡ (p:ℤ)^(d+1)*(b*t) [ZMOD (p^(a+d+1):ℕ)]:=by
      rw [Nat.cast_pow] at hx ⊢
      rw [show a+d+1=d+1+a by omega,pow_add _ (d+1)]
      exact hx.mul_left'
    unfold translate at hy
    convert hy.add (e.mul_right (s.val:ℤ)) using 1 <;> rw [pow_succ] <;> ring
  exact H.free _ hi _ hj _ hk ij ik jk
    ⟨r,l,t,u+p^(d+1)*s.val*t,rx,undo _ _ rx ry,sx,undo _ _ sx sy⟩

theorem shear_load (s:ZMod p) (x:ℕ):
    load a d (0:ZMod p) (translate p d s z) x=load a d s z x:=by
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro j _
  have E:matchAt p d j (0:ZMod p) ((y:ℤ)-x)
      (translate p d s z y-translate p d s z x) ↔
      matchAt p d j s ((y:ℤ)-x) (z y-z x):=by
    simp only [matchAt,translate,ZMod.val_zero,Int.natCast_zero,mul_zero,zero_mul,
      Int.modEq_iff_dvd]
    ring_nf
  simp only [E]

theorem from_missing (H:Feasible p a (a+d+1) z)
    (empty:∀x<p^a,load a d s z x=0) (hk:0<k) (n:ℕ):
    heightIndex p (n*a+k)≤n*(a+d+1)+heightIndex p k:=
  iterate (shear H s) (fun x hx=>by rw [shear_load,empty x hx]) hk n

#print axioms from_missing

end Chain

end Torus
