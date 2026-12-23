import TorusFiveArborReciprocalBlock
namespace Torus.Pencil.Arbor.Depth.Reciprocal
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}

theorem projected (L:a+1≤b)
    (E:∀w∈U,Exact p 0 ((w:ℤ)-x) ∧ matchAt p d 0 r ((w:ℤ)-x) (z w-z x))
    (D:∀y∈U,∀w∈U,¬(p:ℤ)^(a+1)∣(w:ℤ)-y→wt b d r ((w:ℤ)-y) (z w-z y)=0):
    ∃V:Finset ℕ,V⊆range (p^a) ∧ (U.image (fun w=>w%p^(a+1))).card≤V.card ∧
      ∀t∈V,∃w∈U,Meets p d (put r t) z x w (a+1):=by
  have K (w:ℕ) (W:w∈U):∃t<p^a,Meets p d (put r t) z x w (a+1):=by
    obtain ⟨s,S,C,M⟩:=Sector.extend (E w W).1 (E w W).2 (by omega:0<a+1)
    obtain ⟨i,t,T,rfl⟩:=breakdown S
    rw [put_cast] at C
    subst i
    exact ⟨t,T,M⟩
  choose! g P using K
  refine ⟨U.image g,?_,?_,?_⟩
  · intro t T
    obtain ⟨w,W,rfl⟩:=mem_image.mp T
    exact mem_range.mpr (P w W).1
  · let A:=U.image (fun w=>w%p^(a+1))
    have R (s:ℕ) (S:s∈A):∃w∈U,w%p^(a+1)=s:=mem_image.mp S
    choose! f B using R
    apply card_le_card_of_injOn (g ∘ f)
    · exact fun s S=>mem_image_of_mem g (B s S).1
    intro t T v V J
    have I:g (f t)=g (f v):=J
    have N:=(P (f t) (B t T).1).2
    rw [I] at N
    have M:=N.flip.trans (P _ (B v V).1).2
    have F₁:(p:ℤ)^(a+1)∣(f v:ℤ)-f t:=by
      by_contra C
      exact (occupied M (put_cast _ _) C L).ne' (D _ (B t T).1 _ (B v V).1 C)
    have Q:f t≡f v [MOD p^(a+1)]:=by rw [Nat.modEq_iff_dvd,Nat.cast_pow];exact F₁
    exact (B t T).2.symm.trans (Eq.trans Q (B v V).2)
  intro t T
  obtain ⟨w,W,rfl⟩:=mem_image.mp T
  exact ⟨w,W,(P _ W).2⟩

end Torus.Pencil.Arbor.Depth.Reciprocal
