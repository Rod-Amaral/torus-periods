import TorusFiveArborBranchRayMomentSlice
namespace Torus.Pencil.Arbor.Depth.BranchRay.Moment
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


theorem size (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:2≤b) (_A:x∈V) (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x)
    (W:w∈U) (M:Meets p d (put r t) z x w 2):
    (slice r d x z V).card=p*p^(b+1-3):=by
  rw [←pow_succ',show b+1-3+1=b+1-2 by omega,
    ←Sheaf.view H P R (by decide:0<2) (by omega) W M (put_cast _ _)]
  exact congrArg Finset.card (filter_congr (fun y Y=>change _ (G y Y) (ZMod.natCast_zmod_val r)))

omit [Fact p.Prime] in
theorem equal {α:Type} [Fintype α] [DecidableEq α] {f:ℕ→α}
    (Z:#V=Fintype.card α*c)
    (E:∀y∈V,(V.filter (fun v=>f v=f y)).card=c) (u:α):
    (V.filter (fun v=>f v=u)).card=c:=by
  let k (v:α):= (V.filter (fun y=>f y=v)).card
  have B (v:α):k v≤c:=by
    rcases (V.filter (fun y=>f y=v)).eq_empty_or_nonempty with D|⟨y,Y⟩
    · simp [k,D]
    obtain ⟨Q,T⟩:=mem_filter.mp Y
    rw [←T]
    exact (E y Q).le
  apply (B u).eq_of_not_lt
  intro L
  have D:∑v,k v < ∑_:α,c:=sum_lt_sum (fun v _=>B v) ⟨u,mem_univ _,L⟩
  unfold k at D
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ _=>mem_univ _),
    sum_const,card_univ,smul_eq_mul,Z] at D
  exact lt_irrefl _ D

theorem uniform (H:Free p (b+1) n z) (P:Facing p (b+1) d r z V U) (R:r≠0)
    (L:2≤b) (A:x∈V) (G:∀y∈V,(p:ℤ)^1∣(y:ℤ)-x)
    (W:w∈U) (M:Meets p d (put r t) z x w 2) (u:F):
    ((slice r d x z V).filter (fun v=>digit p d r.val z x v-(t:F)*step p x v=u)).card=
      p^(b+1-3):=by
  have E:=(equal (f:=digit p d (put r t) z x)
    (by rw [ZMod.card];exact size H P R L A G W M)
    (fun _ Y=>fibre H P R L A G W M Y) u)
  rw [←E]
  apply congrArg Finset.card
  apply filter_congr
  intro y Y
  obtain ⟨X,D⟩:=mem_filter.mp Y
  rw [affine (G y X) D]

end Torus.Pencil.Arbor.Depth.BranchRay.Moment
