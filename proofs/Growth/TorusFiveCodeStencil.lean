import TorusFiveCodeDouble
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {U:ℤ} {c:ZMod 3}

theorem seen (u:(3:ℤ)^d∣z (put i j.val)-U) (v:(3:ℤ)^d∣z (put l t.val)-U) (r:T) :
    matchAt 3 d 0 r ((put l t.val:ℤ)-put i j.val) (z (put l t.val)-z (put i j.val)) ↔
      readAt z d U l t=readAt z d U i j+r*(l-i) := by
  have g:z (put l t.val)-z (put i j.val)=(3:ℤ)^d*
      ((z (put l t.val)-U)/(3:ℤ)^d-(z (put i j.val)-U)/(3:ℤ)^d):=by
    rw [mul_sub,Int.mul_ediv_cancel' v,Int.mul_ediv_cancel' u]
    ring
  rw [matchAt,Nat.cast_ofNat,g,mul_assoc,show 0+1+d=d+1 by omega,pow_succ]
  have m {A B:ℤ}:(3:ℤ)^d*A≡(3:ℤ)^d*B [ZMOD (3:ℤ)^d*3] ↔ A≡B [ZMOD 3] :=
    ⟨fun h=>Int.ModEq.mul_left_cancel' (by positivity:(3:ℤ)^d≠0) h,fun h=>h.mul_left'⟩
  rw [m,show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff _ _ 3]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,put_cast,
    ZMod.natCast_zmod_val,readAt,Nat.cast_ofNat]
  constructor <;> intro k <;> linear_combination k

def scanD (a b x:T) := oneIf a x + oneIf a x + oneIf b x

structure Stencil (z:ℕ→ℤ) (i:T) (U:ℤ) where
  A:T
  B:T
  C:T
  ne:B≠A
  ac:A≠C
  bc:B≠C
  shared:∀j:T,(3:ℤ)^2∣z (put i j.val)-U
  same:readAt z 2 U i B=readAt z 2 U i A
  diff:readAt z 2 U i A≠readAt z 2 U i C

def Stencil.pairD (X:Stencil z i U) := readAt z 2 U i X.A
def Stencil.singleD (X:Stencil z i U) := readAt z 2 U i X.C

variable (h:Sisters z i l)
include h

theorem Sisters.stencil (B:∀j:T,(3:ℤ)^2∣z (put i j.val)-U) : Nonempty (Stencil z i U) := by
  obtain ⟨a,b,ba,e⟩:=h.bud_ok.duplicate (by decide)
  obtain ⟨c,ca,cb,w⟩:=unused ba
  have g:root 3 (bud z i) a≠root 3 (bud z i) c:=by
    intro v
    have L (k:T):root 3 (bud z i) k=root 3 (bud z i) a:=by
      by_cases m:k=c
      · rw [m,v]
      rcases w k m with rfl|rfl
      · rfl
      exact e
    obtain ⟨x,y,d⟩:=h.split
    exact d ((L x).trans (L y).symm)
  exact ⟨a,b,c,ba,ca.symm,cb.symm,B,sub_eq_zero.mp ((h.link a b).trans (sub_eq_zero.mpr e)),
    sub_ne_zero.mp (fun v=>g (sub_eq_zero.mp ((h.link c a).symm.trans v)))⟩

theorem Sisters.cross2 (X:Stencil z i U) (Y:Stencil z l U) (j r:T) :
    cross 1 2 r z i j.val=scanD Y.pairD Y.singleD (readAt z 2 U i j + r*(l-i)) := by
  rw [h.between (by decide),three Y.A Y.B Y.C Y.ne.symm Y.ac Y.bc,
    sum_insert (by simp [Y.ne.symm,Y.ac]),sum_insert (by simp [Y.bc]),sum_singleton]
  simp only [seen (X.shared j) (Y.shared Y.A),seen (X.shared j) (Y.shared Y.B),
    seen (X.shared j) (Y.shared Y.C),Y.same,scanD,Stencil.pairD,Stencil.singleD,oneIf,add_assoc]
  rfl

theorem Sisters.ready (X:Stencil z i U) :
    root 3 (bud z i) X.B=root 3 (bud z i) X.A :=
  sub_eq_zero.mp ((h.link X.A X.B).symm.trans (sub_eq_zero.mpr X.same))

#print axioms Sisters.cross2

end Torus.Pencil.Trio
