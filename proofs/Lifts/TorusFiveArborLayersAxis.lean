import TorusFiveArborCollapseExamples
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

noncomputable def tally (m n:ℕ) (F G:ι→Point) (V:Finset ι) (u:Play m) (v:Play n):ℤ:=
  ∑i∈V,hit u (F i)*hit v (G i)

theorem collected (m n:ℕ) (F G:ι→Point) (V:Finset ι):Made m n (tally m n F G V):=
  .sum (F:=fun i=>atom m n (F i) (G i)) (fun _ _=>.unit _ _)

theorem conflict (I:x₀∈V) (J:y₀∈V) (N:x₀≠y₀) (P:hit u (F x₀)=1) (Q:hit u (F y₀)=1)
    (K:hit g (G x₀)=1) (L:hit g (G y₀)=1):2≤tally m n F G V u g:=by
  have B:{x₀,y₀}⊆V:=insert_subset I (singleton_subset_iff.mpr J)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg B
    (f:=fun i=>hit u (F i)*hit g (G i))
    (fun _ _ _=>mul_nonneg (hit_nonneg _ _) (hit_nonneg _ _)))
  simp [N,P,Q,K,L]

theorem separate (R:Root p m) (H:digit p A.2≠digit p B.2):
    ∃u:Play m,hit u A=1 ∧ hit u B=1:=by
  refine ⟨patch R (fixed m B.1) (fixed m A.1) (digit p A.2),?_⟩
  simp only [patch_hit,ite_eq_right (Ne.symm H)]
  simp [fixed,hit]

def Common (p:ℕ) (F:ι→Point) (V:Finset ι):Prop:=∃i:ℕ,∀x∈V,digit p (F x).2=i

theorem axis (R:Root p m) (S:Root q n) (H:∀u v,tally m n F G V u v≤1):
    Common p F V ∨ Common q G V:=by
  have B (x) (I:x∈V) (y) (J:y∈V):
      digit p (F x).2=digit p (F y).2 ∨ digit q (G x).2=digit q (G y).2:=by
    by_contra! L
    obtain ⟨u,P,Q⟩:=separate R L.1
    obtain ⟨v,K,T⟩:=separate S L.2
    have N:x≠y:=by intro E;exact L.1 (by rw [E])
    have:=conflict I J N P Q K T
    have:=H u v
    omega
  by_cases E:V.Nonempty
  · obtain ⟨x,I⟩:=E
    by_cases A:∀y∈V,digit p (F y).2=digit p (F x).2
    · exact .inl ⟨_,A⟩
    push Not at A
    obtain ⟨y,J,N⟩:=A
    have T:=(B y J x I).resolve_left N
    refine .inr ⟨digit q (G x).2,?_⟩
    intro z K
    rcases B z K x I with M|M
    · exact ((B z K y J).resolve_left (fun W=>N (W.symm.trans M))).trans T
    exact M
  exact Or.inl ⟨0,fun _ I=>False.elim (E ⟨_,I⟩)⟩

end Layers


end Rect

end Torus.Projection.Energy.Fill
