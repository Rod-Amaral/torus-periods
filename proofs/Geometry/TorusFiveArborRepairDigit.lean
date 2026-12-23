import TorusFiveArborRepairStep
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

variable {x y z₀:ZMod p}

def add (p b:ℕ) (A:Point) (x:ZMod p):Point:=
  (A.1,A.2+(p:ℤ)^b*x.val)

omit [Fact p.Prime] in
theorem old (A:Point) (x:ZMod p):(add p b A x).2≡A.2 [ZMOD (p:ℤ)^b]:=by
  simp [add]

omit [Fact p.Prime] in
theorem change (x y:ZMod p) (eA:e<a):
    Fixed p a (b+1) e (add p b A x) (add p b B y) ↔ Fixed p a (b+1) e A B:=by
  have P:(p:ℤ)^a*((add p b B y).2-(add p b A x).2)≡
      p^a*(B.2-A.2) [ZMOD (p:ℤ)^a*p^b]:=((old _ _).sub (old _ _)).mul_left'
  rw [←pow_add] at P
  exact (P.of_dvd (pow_dvd_pow _ (show b+1+e≤a+b by omega))).dvd_iff

omit [Fact p.Prime] in
theorem below (x y z₀:ZMod p):
    Line (p^a) (p^b) (add p b A x) (add p b B y) (add p b C z₀) ↔
      Line (p^a) (p^b) A B C:=by
  have K (D:Point) (u:ZMod p):(add p b D u).2≡D.2 [ZMOD (p^b:ℕ)]:=by
    rw [Int.natCast_pow];exact old _ _
  exact ⟨line_congr (Int.ModEq.refl _) (K _ _) (Int.ModEq.refl _) (K _ _)
    (Int.ModEq.refl _) (K _ _),line_congr (Int.ModEq.refl _) (K _ _).symm
    (Int.ModEq.refl _) (K _ _).symm (Int.ModEq.refl _) (K _ _).symm⟩

/-- The carry coming from the known digits. -/
def carry (p b:ℕ) (A B C:Point) (W:ℤ):ZMod p:=
  ↑((W*(B.2-A.2)-(C.2-A.2))/(p:ℤ)^b)

theorem equation (E:Far p a e A B C W)
    (L:Line (p^a) (p^b) A B C) (D:Fixed p a (b+1) e A B) (x y z₀:ZMod p):
    (add p b C z₀).2-(add p b A x).2≡W*((add p b B y).2-(add p b A x).2)
      [ZMOD (p:ℤ)^(b+1)] ↔ z₀-x-W*(y-x)=carry p b A B C W:=by
  have D₀:Fixed p a b e A B:=(pow_dvd_pow _ (show b+e≤b+1+e by omega)).trans D
  have P:=Int.modEq_iff_dvd.mp (E.required L le_rfl D₀)
  let r:ℤ:=(W*(B.2-A.2)-(C.2-A.2))/(p:ℤ)^b
  have H:(p:ℤ)^b*r=W*(B.2-A.2)-(C.2-A.2):=Int.mul_ediv_cancel' P
  have G:W*((add p b B y).2-(add p b A x).2)-((add p b C z₀).2-(add p b A x).2)=
      (p:ℤ)^b*(r-((z₀.val:ℤ)-x.val-W*(y.val-x.val:ℤ))):=by
    dsimp [add]
    linear_combination -H
  rw [Int.modEq_iff_dvd,G,pow_succ,
    Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)),
    ←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
  simp [carry,r]

#print axioms equation

end Repair

end Torus.Compression
