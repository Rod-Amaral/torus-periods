import TorusFiveArborBranchRayWakeDigit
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

theorem last (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (D:(q:F)=r) (A:∀w∈U,Meets p d q z x w b) (W:w∈U):#U≤p:=by
  have K:U⊆(range (p^(b+1))).filter (fun y:ℕ=>(p:ℤ)^b∣(y:ℤ)-w):=by
    intro y Y
    refine mem_filter.mpr ⟨mem_range.mpr (P.outside _ Y),?_⟩
    by_contra C
    exact (occupied ((A _ W).flip.trans (A _ Y)) D C (by omega:b≤b+1)).ne'
      (P.closed H R W Y)
  have :=card_le_card K
  simpa only [Tree.residue_size (by omega:b≤b+1) w,Nat.add_sub_cancel_left,pow_one] using this

theorem heavy (T:ℕ→F) (W:p^(a+1)<#U):
    ∃u:F,p^a<#(U.filter fun x=>T x=u):=by
  by_contra! R
  have B:#U=∑u:F,#(U.filter fun x=>T x=u):=by
    simp [sum_card_fiberwise_eq_card_filter]
  have V:∑u:F,#(U.filter fun x=>T x=u)≤∑_:F,p^a:=sum_le_sum (fun i _=>R i)
  rw [←B,sum_const,card_univ,ZMod.card,smul_eq_mul,←pow_succ'] at V
  omega

omit [Fact p.Prime] in
theorem restrict {W:Finset ℕ} (P:Facing p b d r z V U) (S:W⊆U):Facing p b d r z V W:=
  ⟨P.inside,fun x X=>P.outside x (S X),P.full,
    fun x X w Y=>P.hits x X w (S Y)⟩

end Torus.Pencil.Arbor.Depth.BranchRay.Wake
