import TorusFiveArborSumCombine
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

def Traces (r s:ℕ) (A B:Point) (X Y:ℤ):Prop:=
  ∃u:ℤ,B.1-A.1≡u*X [ZMOD r] ∧ B.2-A.2≡u*Y [ZMOD s]

theorem Traces.go (P:Traces r s A B X Y)
    (U:B.1≡C.1 [ZMOD r]) (V:B.2≡C.2 [ZMOD s]):Traces r s A C X Y:=by
  obtain ⟨t,M,N⟩:=P
  exact ⟨t,(U.symm.sub_right _).trans M,(V.symm.sub_right _).trans N⟩

theorem Traces.line (P:Traces r s A A₁ X Y)
    (Q:Traces r s A B₁ X Y) (R:Traces r s A C₁ X Y):Line r s A₁ B₁ C₁:=by
  obtain ⟨u,M,N⟩:=P
  obtain ⟨v,H,I⟩:=Q
  obtain ⟨w,J,K⟩:=R
  refine ⟨v-u,w-u,X,Y,?_,?_,?_,?_⟩
  · simpa only [sub_sub_sub_cancel_right,sub_mul] using H.sub M
  · simpa only [sub_sub_sub_cancel_right,sub_mul] using I.sub N
  · simpa only [sub_sub_sub_cancel_right,sub_mul] using J.sub M
  simpa only [sub_sub_sub_cancel_right,sub_mul] using K.sub N

variable [Fintype κ]
noncomputable def piece (p a d:ℕ) (f:ι→κ→Point) (i:ι) (u:κ):Finset (ι×κ):=
  (copies p a d (f i u) (f i)).image (Prod.mk i)

omit [Fact p.Prime] in
theorem part {x:ι×κ} (Q:x∈piece p a d f i u):
    x.1=i ∧ Copy p a d (f i u) (f x.1 x.2):=by
  obtain ⟨v,T,rfl⟩:=mem_image.mp Q
  exact ⟨rfl,copy_mem T⟩

omit [Fact p.Prime] in
theorem part_size: (piece p a d f i u).card=(copies p a d (f i u) (f i)).card:=
  card_image_of_injective _ (fun _ _ T=>congrArg Prod.snd T)

omit [Fact p.Prime] in
theorem part_nonempty:(piece p a d f i u).Nonempty:=
  ⟨(i,u),mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,Int.ModEq.refl _,Int.ModEq.refl _⟩,rfl⟩⟩

omit [Fact p.Prime] in
theorem trace {x:ι×κ} (Q:x∈piece p a d f i u) (I:Constant r s f)
    (P:Traces r s A (f i u) X Y):Traces r s A (f x.1 x.2) X Y:=by
  rw [(part Q).1]
  exact P.go (I _ _ _).1 (I _ _ _).2

#print axioms Traces.line

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
