import TorusFiveArborPoolClear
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

theorem fail (H:0<h) (K:h≤k) (r:ℕ) (V:ℕ×ℕ→ℤ):
    ¬Safe p k (fiber p (grid p k h r) addr 0) addr V:=by
  intro S
  let Z:ℕ×ℕ:=(p^h,0)
  have M:Z∈fiber p (grid p k h r) addr 0:=by
    refine mem_filter.mpr ⟨mem_insert_self _ _,?_⟩
    rw [addr,Int.modEq_zero_iff_dvd]
    exact (by dsimp [Z];exact dvd_pow_self _ H.ne')
  have A (a:ℕ) (T:a∈left p k h):(0,a)∈fiber p (grid p k h r) addr 0:=by
    refine mem_filter.mpr ⟨mem_grid.mpr (.inr (.inl ⟨rfl,T⟩)),?_⟩
    simp [addr]
  let f (a:ℕ):ℕ:=((↑(V Z - V (0,a))):ZMod (p^k)).val
  have P (a:ℕ):(f a:ℤ)≡V Z-V (0,a) [ZMOD (p:ℤ)^k]:=by
    rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff]
    simp [f]
  have F:(left p k h).image f⊆rest p k h:=by
    intro x X
    obtain ⟨a,T,rfl⟩:=mem_image.mp X
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
    intro D
    have Q:(p:ℤ)^h∣(f a:ℤ):=by exact_mod_cast D
    obtain ⟨t,W⟩:=((P a).of_dvd (pow_dvd_pow _ K)).dvd_iff.mp Q
    have N:(0,a)≠Z:=by
      have:=big (p:=p) H
      simp only [Z,Ne,Prod.mk.injEq]
      omega
    apply S _ (A a T) _ M N t
    rw [Meet,W]
    simp [addr,Z,mul_comm]
  have V₀:Set.InjOn f ↑(left p k h):=by
    intro a X b Y Q
    have R:=P a
    rw [Q] at R
    have J:V (0,a)≡V (0,b) [ZMOD (p:ℤ)^k]:=by
      have U:=(R.symm.trans (P b)).neg.add_right (V Z)
      simpa only [neg_sub,sub_add_cancel] using U
    by_contra D
    apply S _ (A a X) _ (A b Y) (by simp [D]) 0
    rw [Meet,zero_mul,Int.modEq_zero_iff_dvd]
    exact Int.modEq_iff_dvd.mp J
  have W:=card_le_card F
  rw [card_image_of_injOn V₀,left,card_insert_of_notMem (by simp [rest])] at W
  omega

#print axioms fail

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
