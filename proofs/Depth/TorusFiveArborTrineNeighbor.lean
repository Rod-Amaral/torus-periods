import TorusFiveArborTrineSlim
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

open Torus.Pencil.Fuse.Arbor

theorem third (N:B≠A):∃C:F,C≠A ∧ C≠B ∧ ∀u:F,u≠A→u≠B→u=C:=by
  exact (show ∀A B:F,B≠A→∃C:F,C≠A ∧ C≠B ∧ ∀u:F,u≠A→u≠B→u=C by decide) A B N

theorem minority_size (N:B≠A):groupSize 3 m f A≤away 3 m f B:=by
  apply card_le_card
  intro x X
  obtain ⟨K,V⟩:=mem_filter.mp X
  exact mem_filter.mpr ⟨K,fun U=>N (U.symm.trans V)⟩

theorem noise_bound (T:Tint 3 (a+2) d z f) (H:Feasible 3 (a+2) n z)
    (li:L≠I) (ji:J≠I) (jl:J≠L) (G:away 3 (a+1) (f ∘ put L) B≤q)
    (M:Present 3 (a+1) (f ∘ put I) A) (N:B≠A):
    noise (a+1) (f ∘ put J) A B≤q:=by
  obtain ⟨x,X,U⟩:=M
  obtain ⟨C,V,W,P⟩:=third N
  obtain ⟨r,Hr,P₁,Q⟩:=affineThree li ji jl N V W
  have B₁:=T.count (i:=I) X U li (show B-A=r*(L-I) by rw [←P₁];ring)
  have A₁:=T.count (i:=I) X U ji (show C-A=r*(J-I) by rw [←Q];ring)
  have h:=sum_le_sum_of_subset (f:=mass 3 (a+1) d z I x r)
    (subset_univ ({J,L}:Finset (ZMod 3)))
  rw [sum_pair jl] at h
  have R:=load_any (d:=d) H.free (put_lt I X) Hr
  rw [load_step H.lip] at R
  change mass 3 (a+1) d z I x r J + mass 3 (a+1) d z I x r L≤cross (a+1) d r z I x at h
  have :=away_sum 3 (a+1) (f ∘ put L) B
  apply le_trans _ (show groupSize 3 (a+1) (f ∘ put J) C≤q by omega)
  apply card_le_card
  intro y Y
  obtain ⟨K,D₁,D₂⟩:=mem_filter.mp Y
  exact mem_filter.mpr ⟨K,P _ D₁ D₂⟩
end Torus.Pencil.Arbor.Depth.Trine
