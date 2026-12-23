import TorusFiveArborBranchRayIslePower
namespace Torus.Pencil.Arbor.Depth.BranchRay.Isle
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
variable {e c q' w' : ℕ} {X Z:ℤ}

open Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Torus.Pencil.Arbor.Depth.BranchRay.Tide

open Torus.Pencil.Arbor.Depth.BranchRay.Wake
theorem combine (T:Tint p h e g f) (D:e<d) (u:F)
    (Q:∀x<p^h,f x=u → c∣((range (p^h)).filter (fun y=> (p:ℤ)^d∣g y-g x)).card):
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
  exact Q _ (mem_range.mp X) J

theorem divisibility (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:0<b) (A:x∈V) (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x)
    (N:Narrow p d r z x V) (C:p^a<#U):
    p^a∣(Sheaf.joint p 2 d z x V).card:=by
  rw [←Tide.joint (G x A) r.val]
  exact Isle.power H P R G N (by omega:b-1+1=b) (by decide) A
    (ZMod.natCast_zmod_val r) (fun w W=>(P.hits _ A _ W).2) C

theorem colours (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (C:p^a<#U) (B:Block p 2 h σ z g) (E:2+h=b+1) (I:∀x<p^h,σ x∈V)
    (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (T:Tint p h e g f) (D:e<d) (u:F)
    (N:∀x<p^h,f x=u → Narrow p d r z (σ x) V):p^a∣groupSize p h f u:=by
  refine combine T D u (fun x X Y=>?_)
  rw [←Sheaf.inner B X I (by rw [E];exact P.inside)]
  exact Isle.divisibility H P R (by omega) (I _ X) G (N x X Y) C

end Torus.Pencil.Arbor.Depth.BranchRay.Isle
