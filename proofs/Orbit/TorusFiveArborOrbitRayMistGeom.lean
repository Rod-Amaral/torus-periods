import TorusFiveArborOrbitRayMistBounds
namespace Torus.Duplex.Ridge.Mist
open Tide Peel
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {S T:Finset (G q)} {u v:Pt q→ℤ}

variable {X Y:ZMod q→ZMod q} {U V:Finset (ZMod q)} {t l:ZMod q}


theorem meets (A:a≠0) (E:∀x,Y x=a*x^2+b*x+c)
    (X:F→F) (H:x^2≠plane X a b c x)
    (R:act (ray x (plane X a b c x)) (some y)=some z):
    det (y,Y y) (z,Y z) (x,X x)=0:=by
  have P:=ray_line H R
  have C:=normalized A X b c x
  simp only [det,E]
  linear_combination -(z-y)*C+a*(z-y)*P

theorem fixed_hits (N:x^2≠t) (V:Finset (ZMod q))
    (H:∀y∈V,∀z∈V,act (ray x t) (some y)=some z→y=z):
    (hits (V.image some) (ray x t)).card≤2:=by
  let W:=hits (V.image some) (ray x t)
  have Y (p) (I:p∈W):∃y:F,p=some y ∧ t=(y+y)*x-y*y:=by
    obtain ⟨L,R⟩:=mem_filter.mp I
    obtain ⟨y,J,rfl⟩:=mem_image.mp L
    obtain ⟨z,K,M⟩:=mem_image.mp R
    have D:=H y J z K M.symm
    subst z
    exact ⟨y,rfl,ray_line N M.symm⟩
  by_cases C:W.Nonempty
  · obtain ⟨p,I⟩:=C
    obtain ⟨y,_,R⟩:=Y p I
    let B:Finset (Pt q):={some y,some (2*x-y)}
    have G:B.card≤2:=(card_insert_le _ _).trans (by simp)
    apply le_trans _ G
    apply card_le_card
    intro r J
    obtain ⟨z,rfl,E⟩:=Y r J
    have A:(z-y)*(z-(2*x-y))=0:=by linear_combination E-R
    rcases mul_eq_zero.mp A with A|A <;> simp [B,sub_eq_zero.mp A]
  change W.card≤2
  rw [not_nonempty_iff_eq_empty.mp C,card_empty]
  omega

set_option exponentiation.threshold 650000 in
theorem thin_graph (D:16≤d) (Q:d^600000≤q) (M:q≤d*U.card)
    (L:Unbent X U) (C:Arc (Parabola.graph Y)) (H:∀x∈U,X x≠Y x)
    (R:∀u∈U,∀v∈V,∀w∈V,v≠w→det (v,Y v) (w,Y w) (u,X u)≠0):
    d*V.card<q:=by
  have J:2<q:=by
    have E:=Nat.le_self_pow (show 600000≠0 by decide) d
    omega
  obtain ⟨a,b,c,A,E⟩:=Parabola.quadratic J C
  have K:=normalize L H A E
  let S:=listOf (plane X a b c) U
  have B:S.card=U.card:=K.card
  have W:(V.image some).card=V.card:=card_image_of_injective _ (fun _ _=>Option.some.inj)
  have I (g) (Z:g∈S):(hits (V.image some) g).card≤2:=by
    obtain ⟨x,F₁,rfl⟩:=mem_image.mp Z
    have X₀:=K.clear x F₁
    exact fixed_hits X₀ V (fun y Y z Z T=>Classical.byContradiction
      (fun N=>R x F₁ y Y z Z N (meets A E X X₀ T)))
  have P (U:Finset (ZMod q)):U.card≤q:=by simpa only [ZMod.card] using card_le_univ U
  rw [←W]
  exact Tide.incidence D Q (by rwa [B]) (by rw [B];exact P U) K.sparse K.thin
    (by rw [W];exact P V) I

end
end Torus.Duplex.Ridge.Mist
