import TorusFiveCrossLock
namespace Torus.Transversal
open Finset Strips Stack Chord Mirror.Spin
open scoped Classical
noncomputable section
variable {a b c d k r n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {I:Type} [Fintype I] {f:I→Point} {i j u:I}

local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "C" => ZMod c

variable (h:Stage c k q p f)
include h


theorem Stage.still (odd:2<c) (short:p+2*(c^k/p)<4*q)
    (l:low q (f i)=low q (f j)) : low c (f i)=low c (f j) := by
  have x:=h.disjoint odd short l
  obtain ⟨r,y,g,m,b⟩:=h.move j (col q (f j)) (col p (f i))
  refine Eq.trans ?_ (h.still_p odd short y (h.fixed y g m))
  by_contra v
  have H:=h.cap.slice h.right (Nat.mul_pos (Tree.prime q).pos h.small.pos)
    (Tree.prime p).pos (col p (f i))
  rw [mul_comm q c,mul_comm (q^2) (c^k)] at H
  let a:portion f (col p (f i)):=⟨i,part.mpr rfl⟩
  let w:portion f (col p (f i)):=⟨r,part.mpr b⟩
  obtain ⟨u,n⟩:=h.different i
  obtain ⟨s,e,f'⟩:=across h.small (lt_of_lt_of_le (by decide:2<43) h.large) H h.left.symm
    (i:=a) (j:=w) (x.trans y.symm) (l.trans m.symm) v u
  exact n (e.symm.trans (h.disjoint odd short f'))

omit [Fact q.Prime] in
theorem Stage.short (size:4*c^2≤q) (near:p≤3*q) (cheap:c^k<c^2*q) :
    p+2*(c^k/p)<4*q := by
  have u:c^k/p<c^2:=(Nat.div_lt_iff_lt_mul (Tree.prime p).pos).mpr
    (cheap.trans_le (Nat.mul_le_mul_left _ h.order.le))
  omega

#print axioms Stage.still
#print axioms Stage.short

end
end Torus.Transversal
