import TorusFiveArborPerfectChords
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable {α:Type} {D:Finset α} {L:α→κ→κ} {X:ι→κ}

variable {p m j:ℕ} [Fact p.Prime] {f:ι→Point}

namespace Five
variable {i l h:Fin 5} {B:Finset (Dir p)}


theorem line (P:5≤p) (H:¬edge i l) :
    Shares (axisMap p) (blockedSet p) (digit p point 0 i) (digit p point 0 l) := by
  let w:Point:=(dx i l,dy i l)
  have D:w∈chords ∨ (-w.1,-w.2)∈chords:=four i l H
  have K:(w.1:ZMod p)≠0:=by
    rcases D with D|D
    · exact nz P (good _ D).1
    have V:=nz P (good _ D).1
    simpa using V
  have T:lineOf p w∈blockedSet p:=by
    rcases D with D|D
    · exact mem_image_of_mem _ D
    exact mem_image.mpr ⟨_,D,by simp [lineOf]⟩
  refine ⟨lineOf p w,T,?_⟩
  rw [low,low]
  have V:=div_mul_cancel₀ (w.2:ZMod p) K
  simp only [axisMap,lineOf,Prod.mk.injEq,and_true]
  simp only [w,dx,dy,Int.cast_sub] at V ⊢
  linear_combination V

theorem form (P:5≤p) (U:base p⊆B) (J:B⊆univ \ blockedSet p) (N:i≠l) :
    Shares (axisMap p) B (digit p point 0 i) (digit p point 0 l) ↔ edge i l := by
  constructor
  · rintro ⟨a,A,T⟩
    by_contra V
    obtain ⟨b,K,R⟩:=line P V
    have M:a≠b:=fun H=>(mem_sdiff.mp (J A)).2 (H.symm ▸ K)
    exact separated P N (axes p _ _ M _ _ T R)
  intro H
  obtain ⟨a,K,R⟩:=member p H
  exact ⟨a,U K,R⟩

theorem three (p:ℕ) [Fact p.Prime] : (base p).card=3:=by
  simp [base]

theorem grow (P:5≤p) (L:3≤k) (U:2*k≤p+1) :
    ∃D:Finset (Dir p),base p⊆D ∧ D⊆univ \ blockedSet p ∧ D.card=k := by
  have W:base p⊆univ \ blockedSet p:=by
    intro a A
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro Z
    obtain ⟨w,V,rfl⟩:=mem_image.mp Z
    exact good_small P V A
  apply exists_subsuperset_card_eq W (by rw [three];exact L)
  by_cases K:k=3
  · rw [K,←three p]
    exact card_le_card W
  have Q:(blockedSet p).card≤4:=card_image_le.trans (show chords.card≤4 by decide)
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  unfold Dir
  rw [Fintype.card_option,ZMod.card]
  omega

end Five

end Torus.Decomposition
