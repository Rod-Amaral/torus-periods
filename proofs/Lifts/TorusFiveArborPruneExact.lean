import TorusFiveArborPruneMove
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
open Torus.Compression.Pivot.Majority.Rays.Local
variable {x y o:Fin (p^a)} {u v h₀:ℕ} {c:ℕ→ℕ} {w₀:ℕ→ℤ}

theorem Stable.first (S:Stable p a w c) (R:Reach p a d w c)
    (X:u<p^a) (Y:v<p^a) (I:u≠v) (F:First c u v):
    Fast p a (d+1) (adjust p a w c) u v:=by
  intro e E T D
  have B:c u≤c v:=by unfold First at F;omega
  have P:=respect p a w c
  have U:=P _ X
  have V:=(P _ Y).of_dvd (pow_dvd_pow _ (Nat.add_le_add_left B a))
  have L:a+c u<e+(d+1):=by
    by_contra G
    have M:=(V.sub U).of_dvd (pow_dvd_pow _ (not_lt.mp G))
    have:=R u X v Y e E T (M.dvd_iff.mp D)
    omega
  have N:Near p a w c u v:=by
    rw [Near,min_eq_left B,Int.modEq_iff_dvd]
    exact (V.sub U).dvd_iff.mp ((pow_dvd_pow _ L.le).trans D)
  obtain ⟨A,C⟩:=S.delta X Y I N F
  rw [A,C,←sub_sub,sub_self,zero_sub,dvd_neg] at D
  have K:p^(e+(d+1))∣p^(a+c u):=by
    rw [←Int.natCast_dvd_natCast,Int.natCast_pow,Int.natCast_pow]
    exact D
  exact (Nat.not_le.mpr (Nat.pow_lt_pow_right (prime p).one_lt L))
    (Nat.le_of_dvd (Nat.pow_pos (prime p).pos) K)

theorem Stable.short (S:Stable p a w c) (R:Reach p a d w c):
    Short p a (d+1) (adjust p a w c):=by
  intro i X j Y e E T
  have I:i≠j:=by rintro rfl;exact T.2 (by simp)
  by_cases F:First c i j
  · exact S.first R X Y I F _ E T
  have G:First c j i:=by unfold First at *;omega
  exact (S.first R Y X I.symm G).symm _ E T

theorem Stable.repair (S:Stable p a w c) (B:∀i<p^a,c i≤d)
    (H:Lip p z) (Q:∀i<p^a,∃u<p^(a+k),i≡u [MOD p^a] ∧ w i=z u)
    (R:Reach p a d w c):
    Feasible p a (a+(d+1)) (adjust p a w c) ∧ Short p a (d+1) (adjust p a w c):=by
  refine ⟨S.clear (respect _ _ _ _) B ?_,S.short R⟩
  apply lip (respect _ _ _ _) H Q
  intro i
  simp only [adjust,Nat.mod_mod]

theorem Stable.iff_repair (S:Stable p a w c) (B:∀i<p^a,c i≤d)
    (H:Lip p z) (Q:∀i<p^a,∃u<p^(a+k),i≡u [MOD p^a] ∧ w i=z u):
    (∃v,Preserve p a w v c ∧ Feasible p a (a+(d+1)) v ∧ Short p a (d+1) v) ↔
      Reach p a d w c:=by
  constructor
  · rintro ⟨_,P,_,K⟩
    exact necessary P K
  exact fun R=>⟨_,respect _ _ _ _,S.repair B H Q R⟩

theorem build (H:Feasible p (a+k) n z)
    (Q:∀i<p^a,∃u<p^(a+k),i≡u [MOD p^a] ∧ w i=z u)
    (B:∀i<p^a,c i≤d) (V:Enough p a k z w c) (T:Triangles p a w c) (R:Reach p a d w c):
    Block p a (a+(d+1)):=
  ⟨d,rfl,_,((obstruction H Q V).stable T).repair B H.lip Q R⟩

end Torus.Compression.Repair.Prune
