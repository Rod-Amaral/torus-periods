import TorusFiveArborDoubleAxis
namespace Torus.Projection.Box.TwoAxes
open Finset Torus.Shear Rigid
open scoped Classical
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {A B C:Axis ι} {u u₁:A.Play} {v v₁:B.Play} {x y:ℤ}

theorem patch_count (A B:Axis ι) (S:Finset ι) (x:ℤ) (u u₁:A.Play):
    ∃w:A.Play,∀v:B.Play,(both A B S w v).card+(both A B (piece A S x) u₁ v).card=
      (both A B S u₁ v).card+(both A B (piece A S x) u v).card:=by
  obtain ⟨w,W⟩:=A.patch u u₁ x
  refine ⟨w,fun v=>?_⟩
  let T:=both A B S w v
  let V:=both A B S u₁ v
  have P:T.filter (fun i=>A.mark i=x)=both A B (piece A S x) u v:=by
    ext i
    by_cases D:A.mark i=x <;>simp [T,piece,mem,W,D]
  have Q:V.filter (fun i=>A.mark i=x)=both A B (piece A S x) u₁ v:=by
    ext i
    by_cases D:A.mark i=x <;>simp [V,piece,mem,D]
  have R:T.filter (fun i=>¬A.mark i=x)=V.filter (fun i=>¬A.mark i=x):=by
    ext i
    by_cases D:A.mark i=x <;>simp [V,T,mem,W,D]
  have J:=card_filter_add_card_filter_not (s:=T) (fun i=>A.mark i=x)
  have K:=card_filter_add_card_filter_not (s:=V) (fun i=>A.mark i=x)
  rw [P,R] at J
  rw [Q] at K
  unfold T V at *
  omega

theorem Stable.slice (H:Stable A B S) (x:ℤ):Stable A B (piece A S x):=by
  intro u u₁ v
  obtain ⟨w,W⟩:=patch_count A B S x u u₁
  have:=W v
  have:=H w u₁ v
  omega

theorem Stable.cross (H:Stable A B S) (D:¬Positive A B S) (y:ℤ):
    Stable A B (piece B S y):=by
  unfold Positive at D
  push Not at D
  obtain ⟨u₀,v₀,N⟩:=D
  have R (u:A.Play):(both A B S u v₀).card=0:=(H _ _ _).trans
    (card_eq_zero.mpr N)
  intro u u₁ v
  obtain ⟨w,W⟩:=patch_count B A S y v v₀
  have L (l:A.Play):(both A B S l w).card=(both A B (piece B S y) l v).card:=by
    have Z:=W l
    simp only [TwoAxes.flip B A,R,zero_add] at Z
    have T:(both A B (piece B S y) l v₀).card=0:=by
      apply Nat.eq_zero_of_le_zero
      rw [←R l]
      exact card_le_card (fun i I=>mem.mpr ⟨(mem_filter.mp (mem.mp I).1).1,(mem.mp I).2⟩)
    rwa [T,add_zero] at Z
  rw [←L,←L,H u u₁ w]

#print axioms Stable.slice
#print axioms Stable.cross

end Torus.Projection.Box.TwoAxes
