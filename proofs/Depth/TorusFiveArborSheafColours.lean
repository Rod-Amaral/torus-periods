import TorusFiveArborSheafInner
namespace Torus.Pencil.Arbor.Depth.Sheaf
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c : ℕ} {X Z:ℤ}

theorem merge (T:Tint p h e g f) (D:e<d)
    (Q:∀x<p^h,c∣((range (p^h)).filter (fun y=> (p:ℤ)^d∣g y-g x)).card) (u:F):
    c∣groupSize p h f u:=by
  let W:=(range (p^h)).filter (fun x=>f x=u)
  let a (x:ℕ):=g x%(p:ℤ)^d
  change c∣W.card
  rw [card_eq_sum_card_image a]
  apply Finset.dvd_sum
  intro t K
  obtain ⟨x,X,rfl⟩:=mem_image.mp K
  obtain ⟨X,J⟩:=mem_filter.mp X
  have E:W.filter (fun y=>a y=a x)=
      (range (p^h)).filter (fun y=> (p:ℤ)^d∣g y-g x):=by
    ext y
    simp only [W,a,mem_filter,Int.emod_eq_emod_iff_emod_sub_eq_zero,←Int.dvd_iff_emod_eq_zero]
    exact ⟨fun V=>⟨V.1.1,V.2⟩,fun V=>⟨⟨V.1,((T.diff (mem_range.mp X) (mem_range.mp V.1)).mpr
      (dvd_trans (pow_dvd_pow _ D) V.2)).symm.trans J⟩,V.2⟩⟩
  rw [E]
  exact Q _ (mem_range.mp X)

theorem colours (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (K:0<k) (L:k≤b) (C:p^(k-1)≤Reciprocal.coverage p k U)
    (B:Block p j h σ z g) (E:j+h=b+1) (I:∀x<p^h,σ x∈V)
    (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (S:0<j) (J:j≤k+1)
    (T:Tint p h e g f) (D:e<d) (u:F):p^(k+1-j)∣groupSize p h f u:=by
  refine merge T D (fun x X=>?_) u
  rw [←inner B X I (by rw [E];exact P.inside)]
  exact divisibility H P R K L C (I _ X) (G _ (I _ X)) S J

theorem same_row (b:ℕ) (i:F) (x:ℕ) (X:x∈Reciprocal.row b i) (y:ℕ) (Y:y∈Reciprocal.row b i):
    (p:ℤ)^1∣(y:ℤ)-x:=by
  rw [pow_one,←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,Int.cast_natCast]
  exact (row_mem.mp X).2.trans (row_mem.mp Y).2.symm

end Torus.Pencil.Arbor.Depth.Sheaf
