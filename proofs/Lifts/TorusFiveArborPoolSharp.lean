import TorusFiveArborPoolFail
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

namespace Pool
variable {L:ι→ℤ} {T:Finset ι}

namespace Full
variable {F₁₁:ι→ℤ} {R₁:Finset ι}

namespace Threshold
variable {S:Finset ι} {c:ℕ}

namespace Example
variable {x y z:ℕ×ℕ}

theorem impossible (H:0<h) (K:h≤k) (r:ℕ):
    ¬Packed p k (k-1) (grid p k h r) addr 0 1:=by
  intro M
  obtain ⟨V,S⟩:=((fiber_single (L:=addr) (E:=grid p k h r) (p:=p) (X:=0)).take
    (k-1)).packing.mp M.2.1
  apply fail (p:=p) H K r V
  intro i X j Y T t Q
  apply S _ X _ Y T t
  have P (a:ℕ×ℕ):addr a≡head p (k-1) addr a [ZMOD (p:ℤ)^k]:=by
    have U:=head_eq p (k-1) addr a
    rw [show k-1+1=k by omega] at U
    exact U.symm
  exact Int.ModEq.trans Q (((P j).sub (P i)).mul_left t)

theorem sharp (P:2≤k) (p:ℕ) [Fact p.Prime]:
    ∃E:Finset (ℕ×ℕ),E.card+boundary p k=2*p^k+2 ∧
      (0,0)∈E ∧ (1,1)∈E ∧ ¬addr (0,0)≡addr (1,1) [ZMOD p] ∧
      Fits p k (k-1) E addr ∧ ¬Packed p k (k-1) E addr (addr (0,0)) (addr (1,1)):=by
  let h:=k/2
  let r:=k-k/2
  have H:0<h:=by unfold h;omega
  have R:0<r:=by unfold r;omega
  have B:h+r=k:=by unfold r h;omega
  refine ⟨grid p k h r,?_,mem_grid.mpr (.inr (.inl ⟨rfl,mem_insert_self _ _⟩)),
    mem_grid.mpr (.inr (.inr ⟨rfl,?_⟩)),?_,⟨addr,valAt,clear H B,fun _ _=>Int.ModEq.refl _⟩,?_⟩
  · rw [boundary,←add_assoc]
    exact total H B
  · have:=big (p:=p) R
    have:=big (p:=p) (by omega:0<k)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),fun V=>
      (show ¬p^r≤1 by omega) (Nat.le_of_dvd (by decide:0<1) V)⟩
  · simp only [addr,Nat.cast_zero,Nat.cast_one,Int.modEq_iff_dvd,sub_zero]
    exact (Nat.prime_iff_prime_int.mp (Fact.out:p.Prime)).not_dvd_one
  simp only [addr,Nat.cast_zero,Nat.cast_one]
  exact impossible H (by omega) r

#print axioms sharp

end Example

end Threshold

end Full

end Pool

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
