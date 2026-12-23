import TorusFiveArborLayersExamples
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Layers
open Genuine
variable {F G:ι→Point} {x₀ y₀:ι} {R:Root p (p*m)} {Z:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

theorem one (hm:0<m) (A:m.primeFactors.card≤2) (H:Fill.Thin m f V):FullCount m 1 f V:=by
  obtain ⟨p,q,a,b,P,Q,C,E⟩:=Box.Cycle.Pattern.few hm A
  subst m
  exact partial_sheet P Q C H

theorem join {S:Finset ι} (D:S⊆V) (H:FullCount m k f (V \ S)) (K:FullCount m 1 f S):
    FullCount m (k+1) f V:=by
  obtain ⟨α,g,X,E,T⟩:=H
  obtain ⟨β,h,Y,F,U⟩:=K
  rw [card_sdiff_of_subset D] at E
  have:=card_le_card D
  refine ⟨α⊕β,Sum.elim g h,X.disjSum Y,?_,?_⟩
  · rw [card_disjSum,mul_add];omega
  intro t c
  rw [joint,card_disjSum]
  have P:=T t c
  have Q:=U t c
  have J:=sum_sdiff D (f:=fun i=>if (f i).1≡t*(f i).2+c [ZMOD m] then 1 else (0:ℕ))
  simp only [pick,card_filter] at P Q ⊢
  omega

theorem close (hm:0<m) (A:m.primeFactors.card≤2) (H:Sheets m k f V):FullCount m k f V:=by
  induction k generalizing V with
  | zero=>
    obtain ⟨_,K,_⟩:=H
    have B:V=∅:=eq_empty_of_forall_notMem (fun i I=>Nat.not_lt_zero _ (K i I))
    subst V
    exact ⟨Unit,fun _=>(0,0),∅,by simp,fun _ _=>by simp [pick]⟩
  | succ k ih=>
    obtain ⟨z,K,B⟩:=H
    let S:=V.filter fun i=>z i=k
    have T:S⊆V:=filter_subset _ _
    apply join T
    · apply ih
      refine ⟨z,?_,fun i I j J=>B _ (mem_sdiff.mp I).1 _ (mem_sdiff.mp J).1⟩
      intro i I
      obtain ⟨P,Q⟩:=mem_sdiff.mp I
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (K i P)) (fun e=>Q (mem_filter.mpr ⟨P,e⟩))
    apply one hm A
    intro u U
    apply card_le_one.mpr
    intro i I j J
    have R:pick m u f S⊆pick m u f V:=filter_subset_filter _ T
    exact Sheets.inj hm B U (R I) (R J)
      ((mem_filter.mp (mem_filter.mp I).1).2.trans (mem_filter.mp (mem_filter.mp J).1).2.symm)

theorem iff_layers (hm:0<m) (A:m.primeFactors.card≤2):
    Sheets m k f V ↔ FullCount m k f V:=⟨close hm A,fun H=>H.layers hm A⟩

theorem iff_pair (hm:0<m) (A:m.primeFactors.card≤2):
    Pair m f V ↔ FullCount m 2 f V:=by
  refine ⟨?_,fun H=>(H.layers hm A).pair hm⟩
  rintro ⟨S,T,P,Q⟩
  exact join T (one hm A Q) (one hm A P)

end Layers


end Rect

end Torus.Projection.Energy.Fill
