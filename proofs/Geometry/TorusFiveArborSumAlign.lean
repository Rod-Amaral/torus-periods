import TorusFiveArborSumLimit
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

theorem align (D:α≠β) (H:β≠γ) (V:γ≠α) (L:μ+ν+ξ=0):
    ∃t c:ZMod p,μ/(β-γ)=t*α+c ∧ ν/(γ-α)=t*β+c ∧ ξ/(α-β)=t*γ+c:=by
  let x:=μ/(β-γ)
  let y:=ν/(γ-α)
  let t:=(x-y)/(α-β)
  have U:t*(α-β)=x-y:=div_mul_cancel₀ _ (sub_ne_zero.mpr D)
  refine ⟨t,x-t*α,by dsimp only [x];ring,?_,?_⟩
  · change y=_
    linear_combination U
  rw [div_eq_iff (sub_ne_zero.mpr D)]
  have M:x*(β-γ)=μ:=div_mul_cancel₀ _ (sub_ne_zero.mpr H)
  have N:y*(γ-α)=ν:=div_mul_cancel₀ _ (sub_ne_zero.mpr V)
  linear_combination L + M + N + (α-γ)*U

theorem on_cell (A:Fixed F₀ I α) (N:μ≠0) (X:i∈cell G I μ ξ)
    {t c:ZMod p} (L:ξ/μ=t*α+c):On p 1 F₀ G i t.val c.val:=by
  unfold On
  rw [pow_one,←ZMod.intCast_eq_intCast_iff]
  push_cast
  rwa [A _ (mem_filter.mp X).1,label N X,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

omit [Fact p.Prime] in
theorem Clear.reduce (P:Clear p (k+1) F₀ G E)
    (U:I⊆E) (L:∀i∈I,On p 1 F₀ G i t₀ c₀):
    Clear p k F₀ (fun i=>(G i-(t₀*F₀ i+c₀))/p) I:=by
  intro i X j Y l Z ij il jl t c B H V
  exact P _ (U X) _ (U Y) _ (U Z) ij il jl _ _ (step (L i X) B)
    (step (L j Y) H) (step (L l Z) V)

theorem masses (G:ι→ℤ) (I:Finset ι) (μ:ZMod p):
    (∑ξ,(cell G I μ ξ).card)=I.card:=by
  symm
  exact card_eq_sum_card_fiberwise (fun i _=>mem_univ (μ*(G i:ZMod p)))

theorem exists_cell (A:I.Nonempty) (G:ι→ℤ) (μ:ZMod p):
    ∃ξ,0<(cell G I μ ξ).card:=by
  obtain ⟨i,X⟩:=A
  exact ⟨_,card_pos.mpr ⟨i,mem_filter.mpr ⟨X,rfl⟩⟩⟩

#print axioms align

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
