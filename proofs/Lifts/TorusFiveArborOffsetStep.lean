import TorusFiveArborOffsetThree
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

def Step (p a h:ℕ) (F G:ι→ℤ) (I J K:Finset ι) (F₁ F₂ F₃:ι→ZMod p):Prop:=
  ∀μ ν ξ:ZMod p,μ+ν+ξ=0 → ∃t c:ℤ,Track p a F G (sliceAt I F₁ μ) t c ∧
    Track p (a+h) F G (sliceAt J F₂ ν) t c ∧ Track p (a+h) F G (sliceAt K F₃ ξ) t c

theorem Three.next (P:Three p N h F₀ G E I J K δ)
    (X:Track p a F₀ G I t₀ c₀)
    (Y:Track p (a+h) F₀ G J t₀ c₀) (Z:Track p (a+h) F₀ G K t₀ c₀):
    ∃A B C,Step p (a+1) h F₀ G I J K A B C:=by
  let f:=tag p a F₀ G t₀ c₀
  let g:=tag p (a+h) F₀ G t₀ c₀
  refine ⟨fun i=>(f i/(F₀ i:ZMod p))*δ,g,fun i=>-g i,?_⟩
  intro μ ν ξ T
  let w:=μ/δ
  refine ⟨t₀+(p:ℤ)^a*w.val,c₀+(p:ℤ)^(a+h)*ν.val,?_,?_,?_⟩
  · intro i Q
    obtain ⟨D,U⟩:=mem_filter.mp Q
    apply raise_low P.pos (X _ D)
    have R:w=f i/(F₀ i:ZMod p):=by
      dsimp [w]
      rw [←U,mul_div_cancel_right₀ _ P.diff]
    rw [R,div_mul_cancel₀ _ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (P.low i D))]
  · intro j Q
    obtain ⟨D,U⟩:=mem_filter.mp Q
    apply raise_high (Y _ D) (P.mid j D)
    rwa [P.zero _ D,mul_zero,zero_add]
  intro l Q
  obtain ⟨D,U⟩:=mem_filter.mp Q
  apply raise_high (Z _ D) (P.top _ D)
  rw [P.last _ D,show w*δ=μ from div_mul_cancel₀ _ P.diff]
  change -g l=ξ at U
  change g l=μ+ν
  linear_combination -T-U

#print axioms Three.next

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
