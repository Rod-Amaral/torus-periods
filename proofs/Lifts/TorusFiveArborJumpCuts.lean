import TorusFiveArborJumpMissing
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

namespace Jump
open Torus.Chain.Divide Torus.RowGraph
variable {q C h D:ℕ} {I J:ZMod p} {w:ℕ→ℤ}

theorem opens (A:a<b) (B:b≤m) (S:Short p b d z) (D:DeepAt p b (m+1) d z x):
    Works p m z x (a,b):=by
  refine ⟨d,fun E=>?_,D⟩
  let u:=x%p^a
  have P:=Nat.pow_pos (prime p).pos (n:=a)
  have U:u<p^a:=Nat.mod_lt _ P
  have Y:u+p^a<p^b:=by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (prime p).pos A)
    rw [pow_succ]
    have:=(prime p).two_le
    nlinarith
  have X:u<p^b:=by omega
  have R:p^b≤p^(m+1):=Nat.pow_le_pow_right (prime p).pos (by omega)
  have T:Exact p a (((u+p^a:ℕ):ℤ)-u):=by
    rw [Nat.cast_add,Nat.cast_pow,add_sub_cancel_left,Exact,pow_succ]
    refine ⟨dvd_refl _,fun G=>?_⟩
    have V:=Int.natCast_ne_zero.mpr (prime p).ne_zero
    have W:=(Int.mul_dvd_mul_iff_left (pow_ne_zero a V)).mp
      (show (p:ℤ)^a*p∣p^a*1 by simpa using G)
    have J:p∣1:=by exact_mod_cast W
    exact (prime p).not_dvd_one J
  exact S u X _ Y a A T (E u (X.trans_le R) (by simp [Nat.ModEq,u]) _
    (Y.trans_le R) a le_rfl T.1)

def Separates (p m:ℕ) (z:ℕ→ℤ) (x b:ℕ):Prop:=
  ∃d:ℕ,Short p b d z ∧ DeepAt p b (m+1) d z x

noncomputable def cuts (p m:ℕ) (z:ℕ→ℤ) (x:ℕ):Finset ℕ:=
  (range m).filter fun a=>Separates p m z x (a+1)

theorem cuts_le (L:Lip p z) (X:x<p^(m+1)):(cuts p m z x).card≤steps p m z x:=by
  rw [tally L X]
  apply card_le_card
  intro a A
  obtain ⟨V,d,S,D⟩:=mem_filter.mp A
  exact mem_filter.mpr ⟨V,opens (Nat.lt_succ_self a) (mem_range.mp V) S D⟩

theorem separated_bound (O:2<p) (H:Feasible p (m+1) (2*(m+1)+C) z) (k:ℕ):
    p^k*((range (p^(m+1))).filter fun x=>k≤(cuts p m z x).card).card≤
      p^(m+1)*(∑i∈range (C*(p-1)+1),k.choose i*(p-1)^i):=by
  apply le_trans _ (odds O H k)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x X
  obtain ⟨B,A⟩:=mem_filter.mp X
  exact mem_filter.mpr ⟨B,A.trans (cuts_le H.lip (mem_range.mp B))⟩

end Jump

end Torus.Chain.Canopy
