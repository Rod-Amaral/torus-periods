import TorusFiveArborTallTurn
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

def patch (p d:ℕ) (z:ℕ→ℤ) (i:ℕ):Point:=(i,low p d z i)

theorem Together.rectangle (H:Feasible p m (m+(d+h)+1) z) (L:S⊆range (p^m))
    (K:Together p d z S):Cap (p^m) (p^(m+h)) (fun i:S=>patch p d z i):=by
  intro i j k ij ik jk A
  obtain ⟨l,w,u,v,B,C,D,G⟩:=A
  have W (i j:S) (s:ℤ) (X:low p d z j-low p d z i≡s*v [ZMOD ↑(p^(m+h):ℕ)]):
      (p:ℤ)*z j-p*z i≡s*((p:ℤ)^(d+1)*v) [ZMOD ↑(p^(m+(d+h)+1):ℕ)]:=by
    rw [←mul_sub,K.low_eq i.2 j.2,←mul_assoc,←pow_succ',mul_left_comm s,
      show m+(d+h)+1=d+1+(m+h) by omega,pow_add,Nat.cast_mul,Nat.cast_pow]
    exact X.mul_left'
  exact H.free _ (mem_range.mp (L i.2)) _ (mem_range.mp (L j.2)) _ (mem_range.mp (L k.2))
    (Subtype.val_injective.ne ij) (Subtype.val_injective.ne ik) (Subtype.val_injective.ne jk)
    ⟨l,w,u,(p:ℤ)^(d+1)*v,B,W i j _ C,D,W i k _ G⟩

theorem Avoid.turns (L:S⊆range (p^m)) (K:Together p d z S) (B:Avoid m d z r S) :
    Tall.Graph p m (turn r.val (fun i:S=>patch p d z i)) univ:=by
  apply turn_graph (prime p)
  · intro i _ j _ k X G
    have Q:=(K.shift r).follows B.shift
    apply Q _ i.2 _ j.2 k X
    have E (i:ℕ):low p d (translate p d r z) i=low p d z i-(r.val:ℤ)*i:=by
      have W:(p:ℤ)^d ≠ 0:=pow_ne_zero d (Int.natCast_ne_zero.mpr (prime p).ne_zero)
      rw [low,translate,mul_assoc,sub_eq_add_neg,←mul_neg,Int.add_mul_ediv_left _ _ W]
      rfl
    rw [E,E]
    exact G
  intro i _ j _ N D
  apply N
  change (p:ℤ)^m∣(j.val:ℤ)-i.val at D
  rw [←Int.natCast_pow,←Int.modEq_iff_dvd,Int.natCast_modEq_iff] at D
  exact Subtype.ext (D.eq_of_lt_of_lt (mem_range.mp (L i.2)) (mem_range.mp (L j.2)))

end Torus.Chain.Canopy
