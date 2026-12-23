import TorusFiveArborPruneTally
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

def Meet (p d b:ℕ) (z:ℕ→ℤ) (S:ℤ) (x y:ℕ):Prop:=
  z y-z x≡(p:ℤ)^d*S*((y:ℤ)-x) [ZMOD (p:ℤ)^b]

omit [Fact p.Prime] in
theorem Meet.swap (M:Meet p d b z S x y):Meet p d b z S y x:=by
  rw [Meet,←neg_sub,←neg_sub (y:ℤ) (x:ℤ),mul_neg]
  exact Int.ModEq.neg M

omit [Fact p.Prime] in
theorem Meet.next (M:Meet p d b z S x y) (N:Meet p d b z S y o):Meet p d b z S x o:=by
  have K:=Int.ModEq.add M N
  rwa [←mul_add,sub_add_sub_cancel',sub_add_sub_cancel'] at K

omit [Fact p.Prime] in
theorem Meet.line (M:Meet p d (m+d) z S x y) (N:Meet p d (m+d) z S x o):
    Line (p^m) (p^(m+(d+1))) (pt p z x) (pt p z y) (pt p z o):=by
  have V (y:ℕ) (T:Meet p d (m+d) z S x y):
      (p:ℤ)*z y-p*z x≡((y:ℤ)-x)*(p*(p^d*S)) [ZMOD (p^(m+(d+1)):ℕ)]:=by
    rw [←mul_sub,Int.natCast_pow,←Nat.add_assoc,pow_succ',mul_comm ((y:ℤ)-x),mul_assoc]
    exact Int.ModEq.mul_left' T
  exact ⟨(y:ℤ)-x,(o:ℤ)-x,1,p*(p^d*S),by simp [Tree.pt],V _ M,by simp [Tree.pt],V _ N⟩

theorem solve (E:Exact p e ((y:ℤ)-x)) (G:(p:ℤ)^(e+d)∣z y-z x) (n:ℕ):
    ∃S,Meet p d n z S x y:=by
  obtain ⟨t,T⟩:=G
  rw [pow_add,mul_comm ((p:ℤ)^e),mul_assoc] at T
  obtain ⟨S,P⟩:=ratio E (dvd_mul_right ((p:ℤ)^e) t) n
  refine ⟨S,?_⟩
  rw [Meet,T,mul_assoc]
  exact P.mul_left _

omit [Fact p.Prime] in
theorem lift_z (M:Meet p d (m+d) z S x y):
    (pt p z y).2-(pt p z x).2≡(p:ℤ)^(d+1)*S*((y:ℤ)-x) [ZMOD (p:ℤ)^(m+(d+1))]:=by
  simp only [Tree.pt,←mul_sub,←Nat.add_assoc m,pow_succ',mul_assoc]
  rw [Meet,mul_assoc] at M
  exact M.mul_left'

theorem along (E:Far p m e (pt p z x) (pt p z y) (pt p z o) W)
    (L:Line (p^m) (p^(m+(d+1))) (pt p z x) (pt p z y) (pt p z o))
    (G:(p:ℤ)^(e+d)∣z y-z x):
    ∃S,Meet p d (m+d) z S x y ∧ Meet p d (m+d) z S x o:=by
  obtain ⟨S,M⟩:=solve E.2.1 G (m+d)
  refine ⟨S,M,?_⟩
  have F:Fixed p m (m+(d+1)) e (pt p z x) (pt p z y):=by
    rw [Fixed,show m+(d+1)+e=m+(e+d+1) by omega,pow_add _ m,pow_succ']
    simp only [Tree.pt,←mul_sub]
    exact mul_dvd_mul_left _ (mul_dvd_mul_left _ G)
  have V:=E.required L le_rfl F
  have C:((o:ℤ)-x)*(p:ℤ)^(d+1)*S≡W*((y:ℤ)-x)*p^(d+1)*S [ZMOD (p:ℤ)^(m+(d+1))]:=by
    rw [pow_add _ m]
    exact E.2.2.mul_right'.mul_right _
  rw [show ((o:ℤ)-x)*(p:ℤ)^(d+1)*S=p^(d+1)*S*((o:ℤ)-x) by ring,
    show W*((y:ℤ)-x)*(p:ℤ)^(d+1)*S=W*(p^(d+1)*S*((y:ℤ)-x)) by ring] at C
  have U:=V.trans (((lift_z M).mul_left W).trans C.symm)
  simp only [Tree.pt,←mul_sub,←Nat.add_assoc m,pow_succ',mul_assoc] at U
  rw [Meet,mul_assoc]
  exact Int.ModEq.mul_left_cancel' (Int.natCast_ne_zero.mpr (prime p).ne_zero) U

end Switch

end Torus.Compression.Repair.Prune
