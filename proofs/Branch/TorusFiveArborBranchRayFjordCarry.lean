import TorusFiveArborBranchRayFjordLock
namespace Torus.Pencil.Arbor.Depth.BranchRay.Fjord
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
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Quorum
open Torus.Pencil.Arbor.Depth.Chord
variable {l' C U₀ V₀:F} {N J₀ M M₀ b' x' y':ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
variable {V:Finset ℕ}
variable {L:F→Quorum.Poll} {D₀:Quorum.Poll}
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Matrix
open Torus.Pencil.Arbor.Depth.BranchRay.Zebra
variable {M₁:F→F→ℕ}
open Torus.Chain.Canopy.Last
open Torus.Pencil.Arbor.Depth.BranchRay.Fern
open Torus.Pencil.Arbor.Depth.BranchRay.Thicket
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.Jetty
variable {κ:F→F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frost
open Torus.Pencil.Arbor.Depth.BranchRay.Floe
open Torus.Pencil.Arbor.Depth.BranchRay.Ice
open Torus.Pencil.Arbor.Depth.BranchRay.Rime
variable {u₀ v₀:ℤ} {I J O α β γ:F}
open Torus.Pencil.Arbor.Depth.Caravan
open Torus.Pencil.Arbor.Depth.Porch
variable {h₀ h₁:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Frostline
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {σ:ℕ→ℕ} {Z:ℕ→ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Firth
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ m₁ m₂ m₃:ℕ}
open Torus.Pencil.Arbor.Depth.BranchRay.Fen

theorem field (H:Beam (a+2) d z) (T:Tint 3 (a+2) d z f)
    (P:Strong a d z f i A) (I:l≠i) (R:r≠0) (Y:y<3^(a+1))
    (E:A-f (put l y)=r*(i-l)):Field a d (child z i) (f ∘ put i) A r:=by
  intro j J U W L D
  by_cases K:U.Nonempty
  · obtain ⟨x,X⟩:=K
    obtain ⟨Y₁,C⟩:=Sector.aim T (I:=i) (L:=l) (W x X).1 Y (W x X).2.1 rfl E I
    have M:j+1<a+1:=by omega
    obtain ⟨t,_,_,U₁⟩:=Sector.extend Y₁ C (by omega:0<a+1)
    have Z (v:ℕ) (V:v∈U):∃q:ℕ,q<3^(a+1) ∧ (q:F)=r ∧
        partner 3 (a+1) d q z (put l y) (put i v) ∧
        fits 3 (j+1+1) d q ((put i x:ℤ)-put l y) (z (put i x)-z (put l y)):=by
      have N:=Sector.transfer H.lip i (D x X v V)
      exact Sector.exterior Y₁ C M (by omega) N.1 N.2
    choose! g F₁ using Z
    rw [show a-(j+1)=a+1-(j+1+1) by omega,←Torus.Tree.residue_size (p:=3) M t]
    apply card_le_card_of_injOn g
    · intro u W₁
      exact mem_filter.mpr ⟨mem_range.mpr (F₁ _ W₁).1,
        Sector.precise Y₁ (trim U₁ M) (F₁ _ W₁).2.2.2⟩
    intro u W₁ v V G
    have Z₁:=F₁ u W₁
    rw [G] at Z₁
    exact L v V u W₁ (Firth.separated P H I R Y _ Z₁.2.1 _ (W _ W₁) _ (W _ V) Z₁.2.2.1.2 (F₁ _ V).2.2.1.2)
  rw [not_nonempty_iff_eq_empty.mp K,card_empty];exact Nat.zero_le _

theorem carry (G:Wind (a+1) D z f A) (H:Beam (a+2) (a+1) z)
    (T:Tint 3 (a+2) (a+1) z f)
    (N:A≠B) (J:∀l:F,4*3^(a+1)≤9*matrix f (a+1) l B) (i:F):
    Wind a D (child z i) (f ∘ put i) A:=by
  have K (r:F) (R:r≠0):∃l:F,l≠i ∧ A-B=r*(i-l):=by
    let l:=i-(A-B)/r
    exact ⟨l,by simp [l,div_ne_zero (sub_ne_zero.mpr N) R],
      by rw [show i-l=(A-B)/r from sub_sub_cancel _ _,mul_div_cancel₀ _ R]⟩
  refine ⟨subfit H.lip G.fit i,?_,?_⟩
  · intro d U V r R
    by_cases M:d=a+1
    · subst d
      obtain ⟨l,I,E⟩:=K r R
      have L:0<matrix f (a+1) l B:=by
        have :=J l;have :=(show 0<3^(a+1) by positivity);omega
      unfold matrix at L
      obtain ⟨y,Y⟩:=card_pos.mp L
      obtain ⟨Y₁,C⟩:=mem_filter.mp Y
      apply Fjord.field H T _ I R (mem_range.mp Y₁)
      · rw [show f (put l y)=B from C];exact E
      intro x X C₀ w W C₁ Q
      exact (pow_dvd_pow _ (show a+1+(a+1)≤a+1+D by omega)).trans
        (G.fit _ (put_lt i X) C₀ _ (put_lt i W) C₁
          (by rw [dx,pow_succ'];exact mul_dvd_mul_left _ Q))
    exact (G.rays d (by omega) V _ R).down H.lip i
  intro d U V r R x X C
  by_cases M:d=a+1
  · subst d
    obtain ⟨l,I,E⟩:=K r R
    have L:=anchor_count T (i:=i) X C I (r:=r) (A:=A) (U₀:=B) (by linear_combination -E)
    have D₁:=H.cap (put_lt i X) R
    rw [load_step H.lip] at D₁
    have Q:=J l
    unfold matrix at Q
    rw [pow_succ'] at D₁ Q
    omega
  have W:=G.rate d (by omega) V _ R _ (put_lt i X) C
  rw [load_step H.lip,pow_succ'] at W
  omega

end Torus.Pencil.Arbor.Depth.BranchRay.Fjord
