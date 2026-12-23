import TorusFiveArborLensJoin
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

structure Safe (m t D:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F) : Prop where
  shield:Sector.Shield 3 (m+1) t D z f A
  openAt:OpenLevels 3 m t D z f A
  many:SpreadAll (m+1) t D z f A

theorem root (m t:ℕ) (z:ℕ→ℤ) (f:ℕ→F) (A:F):
    Safe m t (t+1) z f A:=by
  constructor <;> intro d J W <;> omega

theorem Safe.down (M:Safe (k+t+1) (t+1) D z f A)
    (H:Feasible 3 (k+t+2) n z) (T:Tint 3 (k+t+2) (t+1) z f)
    (S:Woven k A B (t+1) f) (N:A≠B) (i:F):
    Safe (k+t) t D (child z i) (f ∘ put i) A:=by
  constructor
  · apply M.shield.down H T
    exact Visible.of_common N (fun l _=>(S.flip.down l).find)
  · obtain ⟨y,Y,C⟩:=(S.flip.down (i+1)).find
    exact M.openAt.step H T ⟨i+1,by simp,y,Y,fun Q=>N (Q.symm.trans C)⟩
  exact M.many.down H T N (fun P l _=>(S.flip.down l).large P) (by omega)

theorem Woven.gain (S:Woven k A B t f) (N:A≠B)
    (H:Feasible 3 (k+t+1) n z) (T:Tint 3 (k+t+1) t z f)
    (M:Safe (k+t) t D z f A) (J:t<D):Gain (k+t+1) D z f A:=by
  induction t generalizing n z f with
  | zero=>
    have K:=away_sum 3 (k+1) f A
    have Q:3^k≤away 3 (k+1) f A:=by
      refine S.2.trans ?_
      apply card_le_card
      intro x X
      obtain ⟨X,V⟩:=mem_filter.mp X
      exact mem_filter.mpr ⟨X,fun Y=>N (Y.symm.trans V)⟩
    rw [pow_succ'] at K
    have C:Cover k A 0 f:=⟨S.1,by omega⟩
    exact BranchRay.bottom M.shield M.openAt H T C J
  | succ t ih=>
    have h:=H.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    apply join_rows H.lip T S M.many _ J (Nat.succ_pos t)
    exact fun i=>ih (S.down i) (H.restrict i) (T.down H.lip i)
      (M.down H T S N i) (by omega)
end Torus.Pencil.Arbor.Depth.Lens
