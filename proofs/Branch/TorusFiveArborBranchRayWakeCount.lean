import TorusFiveArborBranchRayWakeLast
namespace Torus.Pencil.Arbor.Depth.BranchRay.Wake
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

/-- With one input residue selected on a projection cell, the exact
number of exterior points controls the divisibility. The exponents of
the occupied branches need not be consecutive. -/
theorem power (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (G:∀x∈V,∀y∈V,(p:ℤ)^1∣(y:ℤ)-x) (N:∀x∈V,Narrow p d r z x V)
    (L:t+j=b) (J:0<j) (A:x∈V) (D:(q:F)=r) (M:∀w∈U,Meets p d q z x w j)
    (C:p^a<#U):p^a∣subsetCount p d q j x z V:=by
  induction t generalizing j U q x a with
  | zero=>
    rw [zero_add] at L
    subst j
    obtain ⟨w,W⟩:=card_pos.mp (lt_trans (Nat.pow_pos (prime p).pos) C)
    have Y:=last H P R D M W
    cases a with
    | zero=>simp
    | succ a=>
      have B:=Nat.pow_le_pow_right (prime p).pos (by omega:1≤a+1)
      rw [pow_one] at B
      omega
  | succ t ih=>
    cases a with
    | zero=>simp
    | succ a=>
      have X (w:ℕ) (W:w∈U):∃u:F,Meets p d (lift q j u) z x w (j+1):=
        choose_digit (P.hits _ A _ W).1 (P.hits _ A _ W).2 (M _ W)
      choose! T Y using X
      obtain ⟨u,Q⟩:=heavy T C
      let S:=U.filter (fun v=>T v=u)
      obtain ⟨w,W⟩:=card_pos.mp (lt_trans (Nat.pow_pos (prime p).pos) Q)
      have B (v:ℕ) (Z:v∈S):Meets p d (lift q j u) z x v (j+1):=by
        obtain ⟨I,E⟩:=mem_filter.mp Z
        exact E ▸ Y _ I
      have E:=lift_base D J u
      rw [keep_lift (G x A) q d j u z]
      by_cases Z:∀v∈U,T v=u
      · apply carry G A
        intro y F₁
        obtain ⟨O,F₂,_⟩:=(mem G A).mp F₁
        exact ih P (by omega:t+(j+1)=b) (by omega) O E
          (fun v I=>F₂.flip.trans (B v (mem_filter.mpr ⟨I,Z v I⟩))) C
      push Not at Z
      obtain ⟨v,I,K⟩:=Z
      obtain ⟨o,O,F₁⟩:=N _ A
      have Y₁:∀y∈panel p d (lift q j u) j x z V,
          Moment.step p x y=0 ∨ Moment.step p x y=o:=by
        intro y Z
        obtain ⟨I,U₁⟩:=mem_filter.mp Z
        exact F₁ y (mem_filter.mpr ⟨I,(Moment.change 0 (G x A y I) (ZMod.natCast_zmod_val r)).mpr
          ((Moment.change 0 (G x A y I) E).mp (trim U₁ (by omega:2≤j+1)))⟩)
      rw [peel H P R (by omega) E A (mem_filter.mp W).1 (B w W) (G _ A) I
        (Y v I) (lift_base D J (T v)) (distinct q j K) O Y₁,pow_succ']
      exact mul_dvd_mul_left _ (ih (restrict P (show S⊆U from filter_subset _ _))
        (by omega:t+(j+1)=b) (by omega) A E B Q)

end Torus.Pencil.Arbor.Depth.BranchRay.Wake
