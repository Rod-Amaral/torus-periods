import TorusFiveArborSurplusPattern
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime]
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι}
variable {c:ι→ℕ}  {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Surplus
variable {x y u v w:ι→ZMod p} {t₀ u₀:ZMod p} {S T U E:Event ι p} {F G B C:Finset (Event ι p)}

def Wide (F:Finset (Event ι p)):Prop:=
  ∀v,(touched F v).Nonempty → p≤(touched F v).card

theorem marked (U:B⊆F) (W:Wide F) (L:(F \ B).card<p)
    (I:S∈B) (Q:Private B S v):touched F v=insert S (F \ B):=by
  have P:=W v ⟨_,mem_filter.mpr ⟨U I,Q.1⟩⟩
  apply eq_of_subset_of_card_le (Q.subset F)
  rw [card_insert_of_notMem (show S∉F \ B from fun E=>(mem_sdiff.mp E).2 I)]
  omega

theorem inner (D:G⊆F):touched G v⊆touched F v:=by
  intro T K
  exact mem_filter.mpr ⟨D (mem_filter.mp K).1,(mem_filter.mp K).2⟩

theorem peel (D:G⊆F) (R:Core G) (L:(touched F v).card<p):
    G⊆F \ touched F v:=by
  intro S I
  refine mem_sdiff.mpr ⟨D I,?_⟩
  intro Q
  exact L.not_ge ((R.distance v ⟨S,mem_filter.mpr ⟨I,(mem_filter.mp Q).2⟩⟩).trans
    (card_le_card (inner D)))

theorem required (U:B⊆F) (W:Wide F) (L:(F \ B).card<p)
    (D:G⊆F) (R:Core G) (J:E∈G) (K:E∉B) (I:S∈exposed B):S∈exposed (G ∩ B):=by
  obtain ⟨S₀,v,Q⟩:=mem_filter.mp I
  have A:=marked U W L S₀ Q
  have T:E∈touched F v:=by rw [A];exact mem_insert_of_mem (mem_sdiff.mpr ⟨D J,K⟩)
  have C:=R.distance v ⟨_,mem_filter.mpr ⟨J,(mem_filter.mp T).2⟩⟩
  have Z:touched G v=touched F v:=by
    apply eq_of_subset_of_card_le (inner D)
    rw [A,card_insert_of_notMem (show S∉F \ B from fun B₀=>(mem_sdiff.mp B₀).2 S₀)]
    omega
  have H:S∈touched G v:=by rw [Z,A];exact mem_insert_self ..
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp H).1,S₀⟩,v,Q.1,
    fun _ M=>Q.2 _ (mem_inter.mp M).2⟩

theorem cut (P:2<p) (V:∀T∈F,Affine T) (H:Flow.Listed F)
    (U:B⊆F) (W:Wide F) (L:(F \ B).card<p) (X:2<(exposed B).card)
    (D:G⊆F) (R:Core G):G⊆B:=by
  intro E J
  by_contra K
  have A:exposed B⊆exposed (G ∩ B):=fun _ I=>required U W L D R J K I
  have Y:(G \ (G ∩ B)).card<p:=by
    apply lt_of_le_of_lt (card_le_card _) L
    intro S I
    obtain ⟨I₁,I₂⟩:=mem_sdiff.mp I
    exact mem_sdiff.mpr ⟨D I₁,fun M=>I₂ (mem_inter.mpr ⟨I₁,M⟩)⟩
  have Z:=limit P R Y (fun _ I=>V _ (D I)) (fun _ I=>crosses (H _ (D I))) inter_subset_left
  exact X.not_ge ((card_le_card A).trans Z)

end Surplus

end Repair

end Torus.Compression
