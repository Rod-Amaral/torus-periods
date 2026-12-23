import TorusFiveArborBoxLine
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
open Function Rigid
variable {S:Finset ℕ} {e:ℕ→ℕ} {i j:ι}

theorem Sheet.common (hm:1<m) (H:Sheet m f V) (X:i∈V) (Y:j∈V):¬Apart m f i j:=by
  intro A
  have K:0<m:=by omega
  let u:ℤ→ℤ:=fun _=>(f j).1
  have U:Local m u:=fun _ _ _ _ _=>.refl _
  obtain ⟨v,B,I,F⟩:=force K ((all_choices K).mpr H) X U
  have J:=(F j A).mpr (mem_filter.mpr ⟨Y,.refl _⟩)
  have E:i=j:=card_le_one.mp (H v B).le _ I _ J
  have L:=(apart_iff K).mp A
  rw [E,sub_self] at L
  simp at L
  omega

variable {W:Finset ι}

theorem combined (hm:0<m) (D:m∣n) (U:Sheet m f V) (B:Sheet m f W)
    (Q:∀i∈V,∀j∈W,Apart m f i j) (G:safe m n f V) (H:safe m n f W):
    safe m n f (V∪W):=by
  intro i I j J l L ij il jl Z
  have K (A:Apart m f i j ∨ Apart m f i l):
      (i∉V ∨ j∉V) ∧ (i∉V ∨ l∉V) ∧ (j∉V ∨ l∉V) ∧
      (i∉W ∨ j∉W) ∧ (i∉W ∨ l∉W) ∧ (j∉W ∨ l∉W):=by
    have M:∃t c:ℤ,∀x:ι,x=i ∨ x=j ∨ x=l → (f x).1 ≡ t*(f x).2+c [ZMOD m]:=by
      rcases A with A|A
      · exact on_tilt hm D A Z
      have R:Line m n (f i) (f l) (f j):=by
        obtain ⟨a,b,u,v,X,Y,E,F⟩:=Z
        exact ⟨b,a,u,v,E,F,X,Y⟩
      obtain ⟨t,c,T⟩:=on_tilt hm D A R
      exact ⟨t,c,fun x h=>T x (by tauto)⟩
    obtain ⟨t,c,T⟩:=M
    have F (A:Finset ι) (Y:Sheet m f A) {x y:ι}
        (X:x=i ∨ x=j ∨ x=l) (E:y=i ∨ y=j ∨ y=l) (ne:x≠y):x∉A ∨ y∉A:=by
      by_contra! h
      have P:=(all_choices hm).mpr Y t c
      exact ne (card_le_one.mp P.le _ (mem_filter.mpr ⟨h.1,T x X⟩)
        _ (mem_filter.mpr ⟨h.2,T y E⟩))
    have X:i=i ∨ i=j ∨ i=l:=.inl rfl
    have Y:j=i ∨ j=j ∨ j=l:=.inr (.inl rfl)
    have R:l=i ∨ l=j ∨ l=l:=.inr (.inr rfl)
    exact ⟨F V U X Y ij,F V U X R il,F V U Y R jl,F W B X Y ij,F W B X R il,F W B Y R jl⟩
  rw [mem_union] at I J L
  rcases I with I|I
  · rcases J with J|J
    · rcases L with L|L
      · exact G _ I _ J _ L ij il jl Z
      have R:=K (.inr (Q _ I _ L))
      exact R.1.elim (fun h=>h I) (fun h=>h J)
    have R:=K (.inl (Q _ I _ J))
    rcases L with L|L
    · exact R.2.1.elim (fun h=>h I) (fun h=>h L)
    exact R.2.2.2.2.2.elim (fun h=>h J) (fun h=>h L)
  rcases J with J|J
  · have R:=K (.inl (Q _ J _ I).symm)
    rcases L with L|L
    · exact R.2.2.1.elim (fun h=>h J) (fun h=>h L)
    exact R.2.2.2.2.1.elim (fun h=>h I) (fun h=>h L)
  rcases L with L|L
  · have R:=K (.inr (Q _ L _ I).symm)
    exact R.2.2.2.1.elim (fun h=>h I) (fun h=>h J)
  exact H _ I _ J _ L ij il jl Z

#print axioms combined

end Box

end Torus.Projection
