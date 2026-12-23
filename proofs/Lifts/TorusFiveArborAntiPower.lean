import TorusFiveArborAntiCap
namespace Torus.Projection.Box.Copies.Secant
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree Torus.Paired
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {V W U:Finset ι} {i j l:ι}
variable {x y z u v w c d:ZMod p} {A B:ZMod p→ZMod p}

open Torus.Mirror Torus.Mirror.Spin Torus.TwoRows
variable {e h:ZMod p→ι}

open Torus.Mirror.Spin.Mixing
variable {S T:Finset (ZMod p)} {c₀ l₀:ℕ}

open scoped Nat
variable [Fintype ι]

omit [Fact p.Prime] in
theorem discard (E:n=r*s) (C:(m*r).Coprime s) (H:Whole p m n f):
    Whole p m r f:=by
  subst n
  have K:(m*r).Coprime p:=H.co.of_dvd_left (Nat.mul_dvd_mul_left _ (dvd_mul_right _ _))
  have J:p.Coprime s:=(H.co.of_dvd_left ((dvd_mul_left s r).trans
    (dvd_mul_left _ m))).symm
  obtain ⟨U,V⟩:=Nat.coprime_mul_iff_left.mp C
  have W:(m*p*(r*p^2)).Coprime (1*s):=by
    rw [one_mul]
    exact (U.mul_left J).mul_left (V.mul_left (J.pow_left 2))
  refine ⟨K,?_,H.size⟩
  intro i j l I B D L
  have T:Line 1 s (f i) (f j) (f l):=
    ⟨(f j).2-(f i).2,(f l).2-(f i).2,0,1,by simp [Int.modEq_one]⟩
  have Z:=(Torus.split W _ _ _).mpr ⟨L,T⟩
  rw [mul_one,mul_right_comm r] at Z
  exact H.cap _ _ _ I B D Z

theorem Whole.power (G:Whole p (q^a) n f) (Q:q.Prime) (A:0<a) (N:0<n)
    (P:Big (q^a) p):Uniform p f:=by
  let b:=n.factorization q
  let s:=ordCompl[q] n
  have E:n=q^b*s:=by rw [mul_comm];exact (Nat.div_mul_cancel (Nat.ordProj_dvd n q)).symm
  have C:q.Coprime s:=Nat.coprime_ordCompl Q N.ne'
  have K:=discard E ((C.pow_left a).mul_left (C.pow_left b)) G
  have T:Whole p (q^a) (q^b*1) f:=by simpa using K
  exact T.uniform Q (by simp [Nat.pow_pos Q.pos])
    (by rw [mul_one];exact dvd_pow_self q A.ne') (by simpa using P)

theorem Whole.single (G:Whole p m n f) (M:1<m) (N:0<n)
    (L:m.primeFactors.card≤1) (P:Big m p):Uniform p f:=by
  have X:=card_pos.mpr (Nat.nonempty_primeFactors.mpr M)
  obtain ⟨q,a,r,Q,A,R,_,E,J⟩:=Cycle.Pattern.take_prime X
  have B:=(Nat.primeFactors_eq_empty.mp (card_eq_zero.mp
    (show r.primeFactors.card=0 by omega))).resolve_left R.ne'
  rw [B,mul_one] at E
  subst m
  exact G.power Q A N P

#print axioms Whole.single

end Torus.Projection.Box.Copies.Secant
