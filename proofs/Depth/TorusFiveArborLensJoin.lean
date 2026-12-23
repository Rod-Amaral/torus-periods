import TorusFiveArborLensClash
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

theorem match_twin (L:Lip 3 z) (T:Tint 3 (k+t+1) t z f)
    (S:Woven k A B t f) (M:SpreadAll (k+t+1) t D z f A)
    (G:∀i:F,Gain (k+t) D (child z i) (f ∘ put i) A)
    (Q:PartialPrefix 3 (k+t+1) d z f A)
    (J:t<d) (H:d<D) (P:0<t)
    (X:x<3^(k+t+1)) (C:f x=A) (V:v<3^(k+t+1)) (I:f v=A)
    (E:Exact 3 t ((v:ℤ)-x))
    (Y:y<3^(k+t+1)) (F₁:f y=A):
    (3:ℤ)^(d+1)∣z y-z x:=by
  by_cases N:(3:ℤ)∣(y:ℤ)-x
  · have Z:=row_gain L G X Y C F₁ (by decide:0<1) (by omega) (by simpa using N)
    exact (pow_dvd_pow _ (by omega:d+1≤1+D)).trans Z
  by_contra W
  obtain ⟨i,u,U,rfl⟩:=breakdown X
  obtain ⟨l,w,B₂,rfl⟩:=breakdown Y
  have K:l≠i:=by
    rintro rfl;apply N;rw [dx];exact dvd_mul_right _ _
  obtain ⟨r,R,A₁⟩:=slope Q K U B₂ C F₁ W
  obtain ⟨q,q',O,Z,A₂,B₃⟩:=M _ J H r R _ X C t P le_rfl
  have R₁:(q:F)≠0:=by rw [O];exact R
  obtain ⟨w',W₁,_,N₁,K₁⟩:=lift_to L S G R₁ H P Y F₁ N (adjust (by simp) A₁ O)
  exact clash L T G H P X C V I E W₁ N₁ R₁ Z A₂ B₃ K₁

theorem join_rows (L:Lip 3 z) (T:Tint 3 (k+t+1) t z f)
    (S:Woven k A B t f) (M:SpreadAll (k+t+1) t D z f A)
    (G:∀i:F,Gain (k+t) D (child z i) (f ∘ put i) A) (J:t<D) (P:0<t):
    Gain (k+t+1) D z f A:=by
  refine ⟨?_,G⟩
  obtain ⟨x,X,C,v,V,I,E⟩:=twins (by omega:t≤k+t) (S.large P)
  suffices K:∀d:ℕ,t+1≤d→d≤D→PartialPrefix 3 (k+t+1) d z f A from K D J le_rfl
  intro d R
  induction d,R using Nat.le_induction with
  | base=>exact fun _=>agree_digit T A
  | succ d R ih=>
    intro W y Y Z w W₁ F₁
    have B₁ (u:ℕ):=match_twin (y:=u) L T S M G (ih (by omega)) R W P X C V I E
    have K:=dvd_sub (B₁ _ W₁ F₁) (B₁ _ Y Z)
    rwa [sub_sub_sub_cancel_right] at K
end Torus.Pencil.Arbor.Depth.Lens
