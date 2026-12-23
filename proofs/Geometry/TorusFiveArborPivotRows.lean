import TorusFiveArborPivotPeriod
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Rows
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {c₀:Fin (p^a)→ℕ}

def index (x:Fin (p^a)) (u:Fin (p^k)):ℕ:=x.val+p^a*u.val

def points (z:ℕ→ℤ) (x:Fin (p^a)) (u:Fin (p^k)):Point:=pt p z (index x u)

omit [Fact p.Prime] in
theorem below (x:Fin (p^a)) (u:Fin (p^k)):index x u<p^(a+k):=by
  unfold index
  rw [pow_add]
  exact (Nat.add_lt_add_right x.isLt _).trans_le
    (by simpa only [Nat.mul_succ,add_comm] using Nat.mul_le_mul_left (p^a) u.isLt)

omit [Fact p.Prime] in
theorem same (x:Fin (p^a)) (u:Fin (p^k)):x.val≡index x u [MOD p^a]:=by
  simp [index,Nat.ModEq,Nat.add_mod]

theorem covers (x:Fin (p^a)) (i:ℕ) (I:i<p^(a+k)) (R:x.val≡i [MOD p^a]):
    ∃u:Fin (p^k),index x u=i:=by
  have K:i/p^a<p^k:=(Nat.div_lt_iff_lt_mul (Nat.pow_pos (prime p).pos)).mpr
    (by rwa [mul_comm,←pow_add])
  refine ⟨⟨_,K⟩,?_⟩
  have E:x.val=i%p^a:=(Nat.mod_eq_of_lt x.isLt).symm.trans R
  simp only [index,E,Nat.mod_add_div]

theorem unique (H:index x t₁=index y t₂):x=y ∧ t₁=t₂:=by
  have E:x=y:=Fin.ext (((same x t₁).trans (by rw [H];exact (same y t₂).symm)).eq_of_lt_of_lt x.isLt y.isLt)
  subst y
  exact ⟨rfl,Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (prime p).pos)
    (Nat.add_left_cancel H))⟩

theorem cap (H:Feasible p (a+k) n z):Cap (p^(a+k)) (p^n) (Function.uncurry (points z :
    Fin (p^a)→Fin (p^k)→Point)):=by
  rintro ⟨i,u⟩ ⟨j,v⟩ ⟨l,w⟩ ij il jl
  have I {i j:Fin (p^a)} {u v:Fin (p^k)} (Q:(i,u)≠(j,v)):index i u≠index j v:=
    fun E=>Q (Prod.ext (unique E).1 (unique E).2)
  exact H.free _ (below i u) _ (below j v) _ (below l w) (I ij) (I il) (I jl)

#print axioms cap

end Rows

end Pivot

end Torus.Compression
