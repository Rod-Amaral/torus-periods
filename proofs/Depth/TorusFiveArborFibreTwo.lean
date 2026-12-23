import TorusFiveArborBranchRayFrostlineConclusion
namespace Torus.Pencil.Arbor.Depth.Fibre
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ : ZMod p}
variable {U V:Finset ℕ}
local notation "F" => ZMod p
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def residual (p d q:ℕ) (z:ℕ→ℤ) (x:ℕ):ℤ:=z x-(p:ℤ)^d*q*x

omit [Fact p.Prime] in
theorem align :
    fits p m d q ((y:ℤ)-x) (z y-z x) ↔
      (p:ℤ)^(m+d) ∣ residual p d q z y - residual p d q z x:=by
  rw [fits,Int.modEq_iff_dvd,←dvd_neg]
  simp only [residual]
  ring_nf

theorem two (H:Free p m n z) (R:(q:F)≠0) (S:U⊆range (p^m))
    (L:∀x∈U,∀y∈U,(p:ℤ)^(m+d) ∣ residual p d q z y - residual p d q z x):
    U.card≤2:=by
  by_cases P:U.Nonempty
  · obtain ⟨x,X⟩:=P
    have V:=Torus.Pencil.unique (d:=d) H (mem_range.mp (S X)) R
    rw [←card_filter] at V
    have Q:U.erase x ⊆ (range (p^m)).filter (partner p m d q z x):=by
      intro y Y
      obtain ⟨D,E⟩:=mem_erase.mp Y
      exact mem_filter.mpr ⟨S E,D.symm,align.mpr (L x X y E)⟩
    have P:=(card_le_card Q).trans V
    rw [card_erase_of_mem X] at P
    omega
  rw [not_nonempty_iff_eq_empty.mp P];decide

theorem capacity (H:Free p (m+k) n z) (R:(q:F)≠0) (S:U⊆range (p^(m+k)))
    (L:∀y∈U,(p:ℤ)^(m+d) ∣ residual p d q z y - residual p d q z x):
    U.card≤2*p^k:=by
  have E:∀y:ℕ,∃v:ℤ,y∈U → residual p d q z y-residual p d q z x=(p:ℤ)^(m+d)*v:=by
    intro y
    by_cases Y:y∈U
    · obtain ⟨v,V⟩:=L y Y
      exact ⟨v,fun _=>V⟩
    exact ⟨0,fun Y₁=>(Y Y₁).elim⟩
  choose v V using E
  let f:ℕ→ZMod (p^k):=fun y=>v y
  have K (a:ZMod (p^k)): (U.filter (fun y=>f y=a)).card≤2:=by
    refine two (d:=d) H R ((filter_subset _ _).trans S) ?_
    intro u J w W
    obtain ⟨J,T⟩:=mem_filter.mp J
    obtain ⟨W,F₁⟩:=mem_filter.mp W
    have D:((v u:ℤ):ZMod (p^k))=v w:=T.trans F₁.symm
    rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd,Nat.cast_pow] at D
    rw [←sub_sub_sub_cancel_right _ _ (residual p d q z x),V w W,V u J,←mul_sub,
      show m+k+d=m+d+k by omega,pow_add _ (m+d)]
    exact mul_dvd_mul_left _ D
  have A:=sum_le_sum (s:=univ) (fun a _=>K a)
  rw [sum_card_fiberwise_eq_card_filter,sum_const,card_univ,ZMod.card,smul_eq_mul] at A
  simpa [mul_comm] using A

end Torus.Pencil.Arbor.Depth.Fibre
