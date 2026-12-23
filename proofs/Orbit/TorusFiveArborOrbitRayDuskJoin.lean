import TorusFiveArborOrbitRayDuskCore
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

variable {G:Net α} {f g:α→Hue}

theorem shuffle (a b c d:Hue) (H:a≠b) (M:c≠d):
    ∃σ:Hue ≃ Hue,σ a=c ∧ σ b=d:=by
  let τ:=Equiv.swap a c
  have E:τ a=c:=by simp [τ]
  have F:τ b≠c:=fun T=>H (τ.injective (E.trans T.symm))
  exact ⟨τ.trans (Equiv.swap (τ b) d),by simp [E];exact Equiv.swap_apply_of_ne_of_ne F.symm M,by simp⟩

def other (W U:Finset α) (a b:α):Finset α:=insert a (insert b (U\W))

theorem Core.rest (C:Core G U W a b):other W U a b⊆U:=by
  apply insert_subset (C.inside C.left)
  exact insert_subset (C.inside C.right) sdiff_subset

theorem Core.join (C:Core G U W a b) (D:Bound G U 4) (N:a≠b)
    (F:Proper G W f) (J:Proper G (other W U a b) g) (A:f a=g a) (B:f b=g b):
    Four G U:=by
  let u:=fun x=>if x∈W then f x else g x
  have T (x) (H:x∈other W U a b):u x=g x:=by
    rcases mem_insert.mp H with rfl|H
    · simp [u,C.left,A]
    rcases mem_insert.mp H with rfl|H
    · simp [u,C.right,B]
    simp [u,(mem_sdiff.mp H).2]
  have S (x) (X:x∈U) (M:x∉W):x∈other W U a b:=
    mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨X,M⟩))
  have V (x y) (X:x∈W) (Y:y∈U) (L:y∉W) (H:G.edge x y):x∈other W U a b:=by
    by_cases P:x=a
    · exact mem_insert.mpr (.inl P)
    by_cases Q:x=b
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl Q)))
    have E:y∈near G W x:=(C.sharp D N X P Q).1.symm ▸ (neighbors.mpr ⟨Y,H⟩:y∈near G U x)
    exact (L (neighbors.mp E).1).elim
  have share (x y) (X:x∈other W U a b) (Y:y∈other W U a b) (H:G.edge x y):u x≠u y:=by
    rw [T x X,T y Y]
    exact J x X y Y H
  refine ⟨u,?_⟩
  intro x X y Y H
  by_cases P:x∈W
  · by_cases Q:y∈W
    · simp only [u,ite_eq_left P,ite_eq_left Q]
      exact F x P y Q H
    exact share _ _ (V _ _ P Y Q H) (S _ Y Q) H
  by_cases Q:y∈W
  · exact share _ _ (S _ X P) (V _ _ Q X P (G.sym H)) H
  exact share _ _ (S _ X P) (S _ Y Q) H

theorem Core.oppose (C:Core G U W a b) (D:Bound G U 4) (N:a≠b)
    (M:Four G W) (L:¬Four G U) (J:Proper G (other W U a b) g):g a=g b:=by
  by_contra V
  obtain ⟨f,F⟩:=M
  have T:f a≠f b:=fun E=>C.fails ⟨f,F,E⟩
  obtain ⟨σ,A,B⟩:=shuffle _ _ _ _ T V
  have H:Proper G W (σ ∘ f):=fun _ X _ Y E=>σ.injective.ne (F _ X _ Y E)
  exact L (C.join D N H J A B)

end
end Torus.Duplex.Dusk
