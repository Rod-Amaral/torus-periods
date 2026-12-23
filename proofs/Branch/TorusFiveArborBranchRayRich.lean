import TorusFiveArborBranchRaySpread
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

def Rich (m t D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F) : Prop :=
  ∀d:ℕ,t<d→d<D→∀r:F,r≠0→∀x<3^m,f x=A→
    ∃q q':ℕ,(q:F)=r ∧ (q':F)=r ∧ ¬(3:ℤ)^2∣(q':ℤ)-q ∧
      Bound 3 m d q 2 z x ∧ Bound 3 m d q' 2 z x

theorem anchor_limit (H:Feasible 3 (m+1) n z)
    (W:w<3^(m+1)) (E:Exact 3 0 ((put i x:ℤ)-w))
    (R:(q:F)≠0) (V:fits 3 (m+1) d q ((put i x:ℤ)-w) (z (put i x)-z w)):
    Bound 3 m d q 2 (child z i) x:=by
  apply Bound.step H.lip
  intro j J Q U S P
  exact exterior_bound H.free W E R V J Q (by decide) S P

omit [Fact p.Prime] in
theorem separate {X Z:ℤ} (E:fits p (m+2) d q' X Z) (V:¬fits p 2 d q X Z):
    ¬(p:ℤ)^2∣(q':ℤ)-q:=by
  intro L
  apply V
  have K:(p:ℤ)^2∣(q:ℤ)-q':=by rw [←neg_sub];exact dvd_neg.mpr L
  exact change_slope (j:=0) (by simp) (trim E (by omega)) K

theorem Rich.down (M:Rich (m+3) (t+1) D z f A)
    (H:Feasible 3 (m+3) n z) (T:Tint 3 (m+3) (t+1) z f)
    (N:A≠B) (G:3^(m+1)<groupSize 3 (m+2) (f ∘ put i) A)
    (Q:∀l:F,l≠i→∀j:F,3^m≤groupSize 3 (m+1) ((f ∘ put l) ∘ put j) B):
    Rich (m+2) t D (child z i) (f ∘ put i) A:=by
  intro d K W r R x X C
  by_cases L:d=t+1
  · subst d
    let l:=i-(A-B)/r
    have P:l≠i:=by simp [l,div_ne_zero (sub_ne_zero.mpr N) R]
    have V:A-B=r*(i-l):=by
      rw [show i-l=(A-B)/r from sub_sub_cancel _ _,mul_div_cancel₀ _ R]
    obtain ⟨y,Y⟩:=card_pos.mp ((Nat.pow_pos (by decide)).trans_le (Q l P 0))
    obtain ⟨Y,B₁⟩:=mem_filter.mp Y
    have Y₁:=put_lt (0:F) (mem_range.mp Y)
    obtain ⟨E,F₁⟩:=aim T X Y₁ (I:=i) (L:=l) C B₁ V P
    obtain ⟨q,_,U,F₂⟩:=extend E F₁ (by omega:0<m+3)
    obtain ⟨w,W₁,B₂,V₁⟩:=spaced H T P V R U G (Q l P) Y₁ B₁ (put i x)
    obtain ⟨E',F'⟩:=aim T X W₁ (I:=i) (L:=l) C B₂ V P
    obtain ⟨q',_,U',F₃⟩:=extend E' F' (by omega:0<m+3)
    exact ⟨q,q',U,U',separate F₃ V₁,anchor_limit H (put_lt l Y₁) E (by rw [U];exact R) F₂,
      anchor_limit H (put_lt l W₁) E' (by rw [U'];exact R) F₃⟩
  obtain ⟨q,q',U,U',E,J,J'⟩:=M _ (by omega) W r R _ (put_lt i X) C
  exact ⟨q,q',U,U',E,Bound.down H.lip J,Bound.down H.lip J'⟩
end Torus.Pencil.Arbor.Depth.BranchRay
