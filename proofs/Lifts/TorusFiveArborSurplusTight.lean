import TorusFiveArborSurplusFree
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

theorem collide (X:x∈S) (Y:x∈T) (I:S≠T) (W:S∈touched F v) (Z:T∈touched F v)
    (Q:Avoids (F \ touched F v) x) (A:∀E∈F,Affine E) (C:Covers F):
    p<(touched F v).card:=by
  by_contra! L
  have B:((touched F v).erase T).card<p:=lt_of_lt_of_le (card_erase_lt_of_mem Z) L
  obtain ⟨t,P⟩:=scalar (F:=(touched F v).erase T) (v₀:=v)
    (fun _ H=>A _ (mem_filter.mp (mem_erase.mp H).2).1)
    (fun _ H=>(mem_filter.mp (mem_erase.mp H).2).2) B x
  apply C
  refine ⟨move x v t,?_⟩
  intro E H
  by_cases D:Affects E v
  · by_cases U:E=T
    · subst E
      intro G
      have N:=Affine.once (A _ H) D G (t₀:=t) (u₀:=0) (by rwa [zero_move])
      exact P _ (mem_erase.mpr ⟨I,W⟩) (by rwa [N,zero_move])
    exact P _ (mem_erase.mpr ⟨U,mem_filter.mpr ⟨H,D⟩⟩)
  exact still D (Q _ (mem_sdiff.mpr ⟨H,fun G=>D (mem_filter.mp G).2⟩)) _

theorem Private.subset (H:Private B S v) (F:Finset (Event ι p)):
    touched F v⊆insert S (F \ B):=by
  intro E L
  obtain ⟨X,Y⟩:=mem_filter.mp L
  by_cases V:E=S
  · exact mem_insert.mpr (.inl V)
  exact mem_insert.mpr (.inr (mem_sdiff.mpr ⟨X,fun T=>H.2 _ T V Y⟩))

theorem tight (R:Core F) (L:(F \ B).card<p) (V:S∈F) (W:S∈B) (H:Private B S v):
    touched F v=insert S (F \ B) ∧ (F \ B).card+1=p:=by
  have C:=R.distance v ⟨S,mem_filter.mpr ⟨V,H.1⟩⟩
  have A:=H.subset F
  have Z:=card_le_card A
  have M:S∉F \ B:=fun D=>(mem_sdiff.mp D).2 W
  rw [card_insert_of_notMem M] at Z
  exact ⟨eq_of_subset_of_card_le A (by rw [card_insert_of_notMem M];omega),by omega⟩

theorem all_changed (R:Core F) (L:(F \ B).card<p)
    (V:S∈F) (W:S∈B) (H:Private B S v) (K:T∈F \ B):Affects T v:=by
  have D:T∈touched F v:=by rw [(tight R L V W H).1];exact mem_insert_of_mem K
  exact (mem_filter.mp D).2

end Surplus

end Repair

end Torus.Compression
