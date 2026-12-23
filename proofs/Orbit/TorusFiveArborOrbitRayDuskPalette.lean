import TorusFiveArborOrbitRayDuskGap
namespace Torus.Duplex.Dusk
open Finset
open scoped Classical
noncomputable section
variable {α:Type} {U V W:Finset α} {x y v a b:α} {n k:ℕ}

open Fill (Shade Sync)
variable [Fintype α] {G:Net α} {H M T:Finset α} {d:ℕ}

theorem extend_colors (A:Alone G T) (f:α→Fin d)
    (X:Proper G ((M ∪ T)ᶜ) f):
    ∃g:α→Fin (d+1),Proper G Mᶜ g ∧ ∀x∈T,g x=Fin.last d:=by
  let g:=fun x=>if x∈T then Fin.last d else (f x).castSucc
  refine ⟨g,?_,fun _ I=>ite_eq_left I⟩
  intro x I y J E
  have B (z:Fin d):z.castSucc≠Fin.last d:=fun h=>z.isLt.ne (congrArg Fin.val h)
  by_cases P:x∈T <;> by_cases Q:y∈T
  · exact (A x P y Q E).elim
  · simpa only [g,ite_eq_left P,ite_eq_right Q] using (B (f y)).symm
  · simpa only [g,ite_eq_right P,ite_eq_left Q] using B (f x)
  have V (z) (Y:z∈Mᶜ) (Z:z∉T):z∈(M ∪ T)ᶜ:=
    mem_compl.mpr (fun H=>(mem_union.mp H).elim (mem_compl.mp Y) Z)
  simp only [g,ite_eq_right P,ite_eq_right Q]
  exact fun H=>X _ (V _ I P) _ (V _ J Q) E (Fin.ext (congrArg (Fin.val (n:=d+1)) H))

theorem Guarded.paint (C:Guarded G H M) (P:0<n) (D:Bound G univ (5*n-1))
    (S:Sparse G univ):
    ∃f:α→Fin (4*n+1),Proper G Mᶜ f ∧ ∀x∈H ∪ fan G M,f x=Fin.last (4*n):=by
  obtain ⟨f,F⟩:=coloring P (D.mono (subset_univ (M ∪ (H ∪ fan G M))ᶜ))
    (S.mono (subset_univ _))
  let σ:Fin n×Hue ≃ Fin (4*n):=Fintype.equivFinOfCardEq (by simp [Hue,mul_comm])
  exact extend_colors C.wall (σ ∘ f) (fun _ X _ Y E=>σ.injective.ne (F _ X _ Y E))

structure Painter (G:Net α) (H M:Finset α) (d:ℕ) where
  clean:Guarded G H M
  pos:0<d
  colour:α→Fin (d+1)
  valid:Proper G Mᶜ colour
  wall:∀x∈H ∪ fan G M,colour x=Fin.last d
  extra:↥M ≃ ↥(gaps d)

theorem painter (C:Guarded G H M) (P:0<n) (D:Bound G univ (5*n-1))
    (S:Sparse G univ) (E:M.card=2^(4*n)-(4*n+1)):Nonempty (Painter G H M (4*n)):=by
  obtain ⟨f,J,W⟩:=C.paint P D S
  exact ⟨⟨C,by omega,f,J,W,Fintype.equivOfCardEq (by simp [count,E])⟩⟩

end
end Torus.Duplex.Dusk
