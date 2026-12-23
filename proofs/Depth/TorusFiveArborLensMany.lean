import TorusFiveArborLensWide
namespace Torus.Pencil.Arbor.Depth.Lens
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
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.Pencil.Arbor.Depth.BranchRay
variable {w w' q' h e : ℕ}

def SpreadAll (m t D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F) : Prop:=
  ∀d:ℕ,t<d→d<D→∀r:F,r≠0→∀x<3^m,f x=A→∀s:ℕ,0<s→s≤t→
    ∃q q':ℕ,(q:F)=r ∧ Exact 3 s ((q':ℤ)-q) ∧ Wide m d q s z x ∧ Wide m d q' s z x

theorem many (H:Feasible 3 (m+2) n z) (T:Tint 3 (m+2) d z f)
    (X:x<3^(m+1)) (C:f (put i x)=A) (R:r≠0)
    (N:A≠B) (G:∀l:F,l≠i→3^m<groupSize 3 (m+1) (f ∘ put l) B)
    (P:0<s) (J:s+1≤m+1):
    ∃q q':ℕ,(q:F)=r ∧ Exact 3 s ((q':ℤ)-q) ∧
      Wide (m+1) d q s (child z i) x ∧ Wide (m+1) d q' s (child z i) x:=by
  let l:=i-(A-B)/r
  have I:l≠i:=by simp [l,div_ne_zero (sub_ne_zero.mpr N) R]
  have L:A-B=r*(i-l):=by
    rw [show i-l=(A-B)/r from sub_sub_cancel _ _,mul_div_cancel₀ _ R]
  let S:=band 3 (m+1) f l B
  have U:S⊆range (3^(m+2)):=band_subset _ _
  have K (w:ℕ) (W:w∈S):∃q:ℕ,q<3^(m+2) ∧ (q:F)=r ∧
      partner 3 (m+2) d q z (put i x) w ∧ Wide (m+1) d q s (child z i) x:=by
    obtain ⟨y,Y,rfl⟩:=mem_image.mp W
    obtain ⟨Y,F₁⟩:=mem_filter.mp Y
    obtain ⟨E,M⟩:=aim T X (mem_range.mp Y) C F₁ L I
    obtain ⟨q,Q,V,O⟩:=extend E M (Nat.zero_lt_succ (m+1))
    have Z:put l y≠put i x:=by
      intro A₁;apply I
      simpa only [put_cast] using congrArg (fun w:ℕ=>(w:F)) A₁
    exact ⟨q,Q,V,(Transversal.symmetric _ _ _ _ _).mpr ⟨Z,O⟩,
      anchor_wide H (put_lt l (mem_range.mp Y)) E (by rw [V];exact R) O J⟩
  choose! g V using K
  have Y:Set.InjOn g S:=by
    intro w W v V₁ B₁
    have Q:=Torus.Pencil.unique (d:=d) (t:=g w) H.free (put_lt i X)
      (by rw [(V w W).2.1];exact R)
    rw [←card_filter] at Q
    apply card_le_one.mp Q
    · exact mem_filter.mpr ⟨U W,(V w W).2.2.1⟩
    rw [B₁]
    exact mem_filter.mpr ⟨U V₁,(V v V₁).2.2.1⟩
  have Z:3^m<(S.image g).card:=by
    rw [card_image_of_injOn Y,show S=band 3 (m+1) f l B from rfl,band_card]
    exact G l I
  have F₁:∀q∈S.image g,q<3^(m+2) ∧ (q:F)=r:=by
    intro q Q
    obtain ⟨w,W,rfl⟩:=mem_image.mp Q
    exact ⟨(V w W).1,(V w W).2.1⟩
  obtain ⟨q,Q,q',Q',E⟩:=adjacent P (by omega) F₁ Z
  obtain ⟨w,W,rfl⟩:=mem_image.mp Q
  obtain ⟨v,V₁,rfl⟩:=mem_image.mp Q'
  exact ⟨_,_,(V w W).2.1,E,(V w W).2.2.2,(V v V₁).2.2.2⟩
end Torus.Pencil.Arbor.Depth.Lens
