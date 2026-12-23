import TorusFiveArborOrbitRayDriftCombine
namespace Torus.Duplex.Ridge.Drift
open Halo (price)
open Crest
open Halo (stash stash_block stash_base stash_disjoint stash_mono stash_old stash_piece Incidence flip match_three)
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}

variable {m k:ℕ} {z:ℤ} {T':Finset (Fin t)}


theorem branch_sum (G:Rate q R) (xy:x≠y)
    (A:Trunk F x T k z) (B:Trunk F y T' k z)
    (K:k≤b) (M:3≤T.card) (N:3≤T'.card)
    (I:∀Z W z,Trunk F x Z (k+1) z→Trunk F y W (k+1) z→
      paid F x y Z W R m):
    paid F x y T T' R (q*m):=by
  apply combine (k:=k) xy
  intro c
  by_cases D:∃w:ℤ,w ≡ z [ZMOD (q^k:ℕ)] ∧ dig q (q^k) w=c
  · obtain ⟨w,V,E⟩:=D
    exact I _ _ w (A.branch M K V E) (B.branch N K V E)
  have V:=(not_nonempty_iff_eq_empty.mp (mt (A.child (c:=c)) D))
  have W:=(not_nonempty_iff_eq_empty.mp (mt (B.child (c:=c)) D))
  rw [V,W]
  exact ⟨0,by simp,Flare.basic G.old G.lt (by simp) (by simp)⟩

theorem carry (G:Rate q R) (xy:x≠y)
    (A:Trunk F x T k z) (B:Trunk F y T' k z)
    (m:ℕ) (E:k+m=b):
    paid F x y T T' R (q^(m+1)):=by
  have big:=G.old
  induction m generalizing k T T' z with
  | zero=>
    rw [show k=b by omega] at A B
    rw [A.terminal,B.terminal,pow_one]
    exact leaf G xy A.steady B.steady
  | succ m ih=>
    by_cases D:3≤T.card ∧ 3≤T'.card
    · rw [pow_succ' q (m+1)]
      exact branch_sum G xy A B (by omega) D.1 D.2
        (fun _ _ _ a b=>ih a b (by omega))
    have L:=A.fits (by omega) E
    have H:=B.fits (by omega) E
    exact ⟨_,base xy,Flare.short big G.lt (by omega) le_rfl
      (Nat.pow_le_pow_right (by omega) (by omega))⟩

end
end Torus.Duplex.Ridge.Drift
