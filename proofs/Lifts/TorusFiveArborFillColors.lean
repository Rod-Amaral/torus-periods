import TorusFiveArborFillCeiling
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


open Box Box.Cycle Box.Cycle.Pattern

def Sheets (m k:ℕ) (f:ι→Point) (V:Finset ι) :=
  ∃g:ι→ℕ,(∀i∈V,g i<k) ∧ ∀i∈V,∀j∈V,Edge m f i j → g i≠g j

def AlwaysSheets (m k d:ℕ) :=
  ∀(α:Type) (f:α→Point) (V:Finset α),Abundant m k d f V → Sheets m k f V

theorem Sheets.inj {g:ι→ℕ} (hm:0<m) (A:∀i∈V,∀j∈V,Edge m f i j → g i≠g j)
    {u:ℤ→ℤ} (L:Local m u) : Set.InjOn g (pick m u f V) :=by
  intro i I j J K
  by_contra N
  obtain ⟨t,c,X,Y⟩:=Rigid.shared_line hm L I J
  obtain ⟨P,Q⟩:=mem_filter.mp X
  obtain ⟨R,T⟩:=mem_filter.mp Y
  exact A i P j R ⟨N,t,c,Q,T⟩ K

theorem AlwaysSheets.safe (hm:0<m) (A:AlwaysSheets m k d):Safe m k d:=by
  intro α f V H u L
  obtain ⟨g,G,B⟩:=A _ _ _ H
  rw [←card_range k]
  exact card_le_card_of_injOn g (fun i I=>mem_range.mpr (G _ (mem_filter.mp I).1))
    (Sheets.inj hm B L)

theorem Sheets.pair (hm:0<m) (A:Sheets m 2 f V) : Pair m f V:=by
  obtain ⟨g,G,B⟩:=A
  have K {S:Finset ι} (T:S⊆V) (H:∀i∈S,∀j∈S,g i=g j):Thin m f S:=by
    intro u L
    apply card_le_one.mpr
    intro i I j J
    have R:pick m u f S⊆pick m u f V:=filter_subset_filter _ T
    exact Sheets.inj hm B L (R I) (R J) (H _ (mem_filter.mp I).1 _ (mem_filter.mp J).1)
  let S:=V.filter fun i=>g i=0
  have T:S⊆V:=filter_subset _ _
  refine ⟨S,T,K T (fun _ I _ J=>(mem_filter.mp I).2.trans (mem_filter.mp J).2.symm),
    K sdiff_subset ?_⟩
  have P (i) (I:i∈V \ S):g i=1:=by
    obtain ⟨M,Q⟩:=mem_sdiff.mp I
    have N:g i≠0:=fun Y=>Q (mem_filter.mpr ⟨M,Y⟩)
    have :=G i M
    omega
  exact fun _ I _ J=>(P _ I).trans (P _ J).symm

theorem colors (A:Layers m f k V): Sheets m k f V:=by
  induction A with
  | none=> exact ⟨fun _=>0,by simp⟩
  | @next k V W L B _ ih =>
    obtain ⟨g,G,H⟩:=ih
    refine ⟨fun i=>if i∈W then k else g i,?_,?_⟩
    · intro i I
      dsimp only
      split
      · omega
      rename_i Z
      exact (G i (mem_sdiff.mpr ⟨I,Z⟩)).trans (Nat.lt_succ_self _)
    intro i I j J E
    dsimp only
    split <;>split
    · rename_i X Y;exact False.elim (E.diff B X Y)
    · rename_i X Y;exact (G _ (mem_sdiff.mpr ⟨J,Y⟩)).ne'
    · rename_i X Y;exact (G _ (mem_sdiff.mpr ⟨I,X⟩)).ne
    rename_i X Y
    exact H _ (mem_sdiff.mpr ⟨I,X⟩) _ (mem_sdiff.mpr ⟨J,Y⟩) E

end Torus.Projection.Energy.Fill
