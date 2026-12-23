import TorusFiveArborDivideParts
namespace Torus
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Chain
open Torus.Pencil Torus.Digits Torus.Tree
variable [Fact p.Prime] {x y l i j:ℕ} {z w:ℕ→ℤ} {s:ZMod p}

namespace Divide
open Torus.Pencil.Arbor.Depth
variable {U V R T X Y:ℤ} {D h c t:ℕ}

theorem reconstruct (H:Feasible p a (a+d+1) z) (S:Short p a (d+1) z)
    (E:Deep p a (a+k) (d+1) z) (W:Parts p a k (d+1) (b+1) z) (ab:k≤b+1):
    Feasible p (a+k) (a+d+1+b+1) z:=by
  refine ⟨H.lip,?_⟩
  intro i hi j hj l hl ij il jl line
  apply checkThree H S E W ab hi hj hl ij il jl
  obtain ⟨r,s,t,u,rx,ry,sx,sy⟩:=line
  simp only [Int.natCast_pow] at rx ry sx sy
  have flat:Digits.Flat ((p:ℤ)^(a+k)) ((p:ℤ)^(a+d+1+b+1))
      (Tree.pt p z i) (Tree.pt p z j)
        (Tree.pt p z l):=
    ⟨r*t,r*u,s*t,s*u,rx.symm,ry.symm,sx.symm,sy.symm,by ring⟩
  rw [pow_succ' _ (a+d+1+b),←one_mul ((p:ℤ)^(a+k))] at flat
  apply shrink one_ne_zero (Int.natCast_ne_zero.mpr (prime p).ne_zero) flat <;>
    simp [pair,Tree.pt,mul_sub]



theorem criterion (hk:0<k) (kh:k≤h)
    (E:Deep p a (a+k) (d+1) z) (S:Short p a (d+1) z):
    Feasible p (a+k) (a+(d+1)+h) z ↔
      Feasible p a (a+(d+1)) z ∧ Parts p a k (d+1) h z:=by
  constructor
  · intro H
    refine ⟨project H (by omega) E S,?_⟩
    obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
    intro x hx
    obtain ⟨w,W,I⟩:=tail H E hx
    exact ⟨w,W,I.2⟩
  rintro ⟨H,W⟩
  obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
  rw [←add_assoc] at H
  rw [show a+(d+1)+b.succ=a+d+1+b+1 by omega]
  exact reconstruct H S E W kh

#print axioms reconstruct
#print axioms criterion

end Divide

end Chain

end Torus
