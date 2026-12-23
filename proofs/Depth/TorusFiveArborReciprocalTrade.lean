import TorusFiveArborReciprocalSeparate
namespace Torus.Pencil.Arbor.Depth.Reciprocal
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}

def coverage (p h:ℕ) (U:Finset ℕ):ℕ:=(U.image (fun w=>w%p^h)).card

theorem trade (H:Free p (j+(a+1)) n z)
    (B:Block p j (a+1) σ z g) (J:0<j) (R:r≠0) (X:x<p^(a+1))
    (W:∀w∈U,w<p^(j+(a+1)))
    (E:∀w∈U,Exact p 0 ((w:ℤ)-σ x) ∧ matchAt p d 0 r ((w:ℤ)-σ x) (z w-z (σ x)))
    (D:∀y∈U,∀w∈U,¬(p:ℤ)^(a+1)∣(w:ℤ)-y→wt (j+(a+1)) d r ((w:ℤ)-y) (z w-z y)=0):
    coverage p (a+1) U+load (a+1) d r g x≤p^a:=by
  obtain ⟨V,L,C,Y⟩:=projected (show a+1≤j+(a+1) by omega) E D
  let Z (t:ℕ):=∑y∈range (p^(a+1)),if partner p (a+1) d (put r t) g x y then 1 else 0
  have K (t:ℕ):(if t∈V then 1 else 0)+Z t≤1:=by
    have I:(put r t:F)≠0:=(put_cast _ _).trans_ne R
    by_cases M:t∈V
    · obtain ⟨w,T,A⟩:=Y t M
      rw [ite_eq_left M,show Z t=0 from sum_eq_zero fun y N=>ite_eq_right
        (no_overlap H B J (by omega) I X (mem_range.mp N) (W _ T) (E w T).1 A)]
    rw [ite_eq_right M,zero_add]
    exact Block.at_most H B X I
  have Q:=sum_le_sum (s:=range (p^a)) (fun t _=>K t)
  rw [sum_add_distrib,←card_filter,filter_mem_eq_inter,inter_eq_right.mpr L,sum_const,
    card_range,smul_eq_mul,mul_one] at Q
  apply le_trans (Nat.add_le_add C _) Q
  unfold load Z
  rw [sum_comm (s:=range (p^a))]
  exact sum_le_sum (fun y N=>charged X (mem_range.mp N) d r g)

end Torus.Pencil.Arbor.Depth.Reciprocal
