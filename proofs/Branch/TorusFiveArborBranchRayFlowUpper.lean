import TorusFiveArborBranchRayFlowStep
namespace Torus.Pencil.Arbor.Depth.BranchRay.Flow
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a n m t d k b D x y q c j u v:ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l r:ZMod p} {X Z:ℤ}

theorem upper (H:Feasible p (m+1) n z) (J:n=m+1+(b+D+1)) (X:x<p^(m+1)):
    need p (m+1) b D z x≤((b+1)*(p-1)+1)*p^m:=by
  unfold need
  rw [←allowed_size (p:=p) (Nat.succ_pos b)]
  apply le_trans (sum_le_card_nsmul _ _ (p^m) _)
  · rw [smul_eq_mul]
  rintro ⟨d,r⟩ W
  obtain ⟨V,Z⟩:=allowed_iff.mp W
  have K (y:ℕ) (Y:y<p^(m+1)):load (m+1) (d+D) r z y≤p^m:=by
    rcases Z with N|N
    · exact load_any H.free Y N
    exact top_limit H.free (by omega) Y _
  have B₁:gap (m+1) (d+D) r z x≤p^m-load (m+1) (d+D) r z x:=
    gap_le (fun y Y _=>by have:=K y Y;omega)
  dsimp only [toll]
  have :=K x X
  omega

def Budget (p m b D M:ℕ) [Fact p.Prime] (z:ℕ→ℤ):Prop:=
  ∀x<p^(m+1),need p (m+1) b D z x≤M*p^m

theorem root_budget (H:Feasible p (m+1) n z) (J:n=m+1+(b+D+1)):
    Budget p m b D ((b+1)*(p-1)+1) z:=fun _ X=>upper H J X

theorem Budget.down {M:ℕ} (W:Budget p (m+1) b (D+1) M z)
    (H:Feasible p (m+2) n z) (P:Prefix p (m+2) D z) (i:ZMod p):
    Budget p m (b+1) D M (child z i):=by
  intro x X
  have K:=(step H P X i b).trans (W _ (put_lt i X))
  rw [pow_succ',mul_left_comm M] at K
  exact Nat.le_of_mul_le_mul_left K (prime p).pos

theorem Budget.three {M:ℕ} (W:Budget 3 m b D M z) (X:x<3^(m+1)):
    Reserve.need (m+1) b D z x≤M*3^m:=by
  rw [←need_three]
  exact W _ X

theorem level729 (H:Feasible 3 6 14 z) (P:Prefix 3 6 5 z) (i l:ZMod 3):
    Budget 3 3 3 4 5 (child (child z i) l):=by
  have W:Budget 3 5 1 6 5 z:=root_budget H (b:=1) (D:=6) rfl
  exact (W.down H P i).down (H.restrict i) (P.down H.lip i) l
end Torus.Pencil.Arbor.Depth.BranchRay.Flow
