import TorusFiveArborShift
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def loss (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (r:K):=27-fund z C p 3 r

theorem loss_eq (z:ℕ→ℤ) (C:Policy 3) (p:ℤ) (r:K):fund z C p 3 r+loss z C p r=27:=
    Nat.add_sub_of_le (low_fund z C p 3 r)

theorem charge3 (cap:Plan z B C) (g:3<B) (D:paid z C p 3=162) (u:K)
    {s t v:ℕ}
    (X:3*s≤outside z h i (augment p 4 u) 3 1+loss z C p 1+2)
    (Y:3*t≤outside z h i (augment p 4 u) 3 2+loss z C p 2+2)
    (Z:3*v+loss z C p 1+loss z C p 2≤outside z h i (augment p 4 u) 3 0+2):
    charging (nextType z C h i p 2 u) s t v:=by
  intro G
  let q:=addDigit p 2 u
  rw [nextSize] at G
  have V:ActiveAt z h i q 3:=(active _ _ _ _ 3).mpr G
  have A:=creditAt cap g.le V 1 (.inl (by decide))
  have L:=creditAt cap g.le V 2 (.inl (by decide))
  obtain ⟨S,P⟩:=gather cap h i q (by omega:2≤B)
  have W:=after cap g P V
  have F:=pay_same z C (keep p 2 u)
  rw [←F,pay_next,D] at W
  have I:=refines (p:=p) (u:=u) (d:=2) cap (by omega) P
  have J (n:ℕ):slot n≤3:=by unfold slot;omega
  have U (r:K):fund z C q 3 r+loss z C p r=27:=by
    change fund z C (augment p (3+1) u) 3 r+_=_
    rw [fresh];exact loss_eq z C p r
  have X1:=U 1
  have Y1:=U 2
  change 3*s≤outside z h i q 3 1+loss z C p 1+2 at X
  change 3*t≤outside z h i q 3 2+loss z C p 2+2 at Y
  change _≤outside z h i q 3 0+2 at Z
  have R:=relax P.rows (show roomAt z C h i q 3 1≤slot s by unfold slot;omega)
    (show roomAt z C h i q 3 2≤slot t by unfold slot;omega) (J s) (J t)
  have T:=((decrease I (J s) (J t)).2.trans R)
  rw [quoteAt _ _ _ _ _ _ _ (J s) (J t)]
  have E1:=loss_eq z C p 1
  have E2:=loss_eq z C p 2
  rw [show (2:ℕ)+1=3 by decide] at W
  omega

theorem adjust (cap:Plan z B C) (g:3<B) (D:paid z C p 3=162) {s t v:ℕ}
    (X:3*s≤farther z h p 3 1+loss z C p 1+2)
    (Y:3*t≤farther z h p 3 2+loss z C p 2+2)
    (Z:3*v+loss z C p 1+loss z C p 2≤farther z h p 3 0+2):
    payable (layout z C h p 2) s t v:=by
  intro i u
  rw [layoutSize]
  apply charge3 cap g D
  · rw [at_digit z h i p 3 u 1];norm_num;omega
  · rw [at_digit z h i p 3 u 2];norm_num;omega
  rw [at_digit z h i p 3 u 0];norm_num;omega

#print axioms adjust
#print axioms charge3

end Torus.Pencil.Fuse.Arbor
