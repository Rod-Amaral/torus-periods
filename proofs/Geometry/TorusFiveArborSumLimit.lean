import TorusFiveArborSumCell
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

theorem label (N:μ≠0) (X:i∈cell G I μ ξ): (G i:ZMod p)=ξ/μ:=by
  rw [eq_div_iff N,mul_comm]
  exact (mem_filter.mp X).2

theorem limit (P:Clear p (k+1) F₀ G E)
    (A:Fixed F₀ I α) (B:Fixed F₀ J β)
    (IE:I⊆E) (JE:J⊆E) (J₁:J.Nonempty) (D:α≠β) (N:μ≠0) (ξ:ZMod p):
    (cell G I μ ξ).card≤p^k:=by
  obtain ⟨j,H⟩:=J₁
  let t:ZMod p:=(ξ/μ-G j)/(α-β)
  have L (i:ι) (V:i∈cell G I μ ξ):
      G i-G j≡t.val*(F₀ i-F₀ j) [ZMOD (p:ℤ)^1]:=by
    rw [pow_one,←ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [A _ (mem_filter.mp V).1,B _ H,label N V]
    simpa [t] using (div_mul_cancel₀ (ξ/μ-(G j:ZMod p)) (sub_ne_zero.mpr D)).symm
  let T:=cell G I μ ξ
  have C (i:T):∃w:ZMod (p^k),
      On p (k+1) F₀ G i.val (t.val+(p:ℤ)*w.val) (G j-(t.val+(p:ℤ)*w.val)*F₀ j):=by
    have V:=B.free A (Ne.symm D) H (mem_filter.mp i.property).1
    obtain ⟨w,W⟩:=Rays.solve V (show G i.val-G j≡(F₀ i.val-F₀ j)*t.val [ZMOD (p:ℤ)^1] by
      rw [mul_comm];exact L i i.property) k
    rw [pow_one,add_comm 1 k] at W
    refine ⟨w,?_⟩
    unfold On
    have R:=W.add_right (G j)
    rw [sub_add_cancel] at R
    convert R using 1
    ring
  choose v W using C
  have inject:Function.Injective v:=by
    intro x y e
    by_contra Q
    have X:= (mem_filter.mp x.property).1
    have Y:= (mem_filter.mp y.property).1
    apply P _ (IE X) _ (IE Y) _ (JE H) (fun U=>Q (Subtype.ext U))
      (different A B D X H) (different A B D Y H) _ _ (W x) (by rw [e];exact W y)
    simp [On]
  simpa only [Fintype.card_coe,ZMod.card] using Fintype.card_le_of_injective v inject

#print axioms limit

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
