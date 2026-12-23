import TorusFiveArborBranchRayChoices
namespace Torus.Pencil.Arbor.Depth.BranchRay
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}

def Complete (k d:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop :=
  ∃U:Finset ℕ,U⊆range (3^(k+2)) ∧ U.card=3^k ∧
    ∀w∈U,(3:ℤ)^2∣(w:ℤ)-x ∧ (3:ℤ)^(d+2)∣z w-z x

theorem Complete.avoid (V:Complete k d z x) (Y:y<3^(k+2))
    (L:¬(3:ℤ)∣(y:ℤ)-x) (K:Bound 3 (k+2) d q 2 z x):
    ¬fits 3 2 d q ((y:ℤ)-x) (z y-z x):=by
  intro F₁
  obtain ⟨U,S,C,P⟩:=V
  have E:insert y U⊆range (3^(k+2)):=insert_subset (mem_range.mpr Y) S
  have I:y∉U:=by
    intro U₁
    apply L
    simpa using (pow_dvd_pow _ (show 1≤2 by omega)).trans (P _ U₁).1
  have T:=K 0 (by omega) _ E (by
    intro w W
    refine ⟨by simp,?_⟩
    rcases mem_insert.mp W with rfl|W
    · exact F₁
    obtain ⟨D₁,D₂⟩:=P _ W
    rw [fits,zero_add,add_comm 2,pow_add,Int.modEq_iff_dvd]
    apply dvd_sub
    · rw [mul_assoc]
      exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right D₁ _)
    rwa [←pow_add])
  rw [card_insert_of_notMem I,C,show k+2-(0+2)=k by omega] at T
  omega

theorem complete (H:Lip 3 z) (T:Tint 3 (k+2) 1 z f)
    (Z:PartialPrefix 3 (k+1) D (child z i) (f ∘ put i) A) (V:d<D)
    (X:x<3^(k+1)) (C:f (put i x)=A):Complete k d z (put i x):=by
  obtain ⟨l,u,U,rfl⟩:=breakdown X
  refine ⟨(range (3^k)).image (put i ∘ put l),?_,?_,?_⟩
  · intro w E
    obtain ⟨y,Y,rfl⟩:=mem_image.mp E
    exact mem_range.mpr (put_lt i (put_lt l (mem_range.mp Y)))
  · rw [card_image_of_injective _ ((put_injective i).comp (put_injective l)),card_range]
  intro w E
  obtain ⟨y,Y,rfl⟩:=mem_image.mp E
  simp only [Function.comp_apply]
  have P:(↑(3:ℕ):ℤ)^2∣(put i (put l y):ℤ)-put i (put l u):=by
    rw [dx,dx,pow_two,←mul_assoc]
    exact dvd_mul_right _ _
  refine ⟨P,?_⟩
  have Y₁:=put_lt l (mem_range.mp Y)
  have B₁:f (put i (put l y))=A:=by
    rw [←C]
    apply Eq.symm
    exact (T.diff (put_lt i X) (put_lt i Y₁)).mpr (H P)
  rw [dy H,pow_succ']
  exact mul_dvd_mul_left _ ((pow_dvd_pow _ V).trans (Z _ X C _ Y₁ B₁))
end Torus.Pencil.Arbor.Depth.BranchRay
