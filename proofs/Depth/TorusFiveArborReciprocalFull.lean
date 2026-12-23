import TorusFiveArborReciprocalTrade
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

structure Facing (p m d:ℕ) (r:ZMod p) (z:ℕ→ℤ) (V U:Finset ℕ):Prop where
  inside:∀x∈V,x<p^m
  outside:∀x∈U,x<p^m
  full:V.card=p^(m-1)
  hits:∀x∈V,∀w∈U,Exact p 0 ((w:ℤ)-x) ∧ matchAt p d 0 r ((w:ℤ)-x) (z w-z x)

theorem Facing.closed (P:Facing p (a+1) d r z V U) (H:Free p (a+1) n z)
    (R:r≠0) (Y:y∈U) (W:w∈U):wt (a+1) d r ((w:ℤ)-y) (z w-z y)=0:=by
  let c (x:ℕ):=wt (a+1) d r ((x:ℤ)-y) (z x-z y)
  have I:w∉V:=by
    intro K
    exact (P.hits w K w W).1.2 (by simp)
  have A:insert w V⊆range (p^(a+1)):=by
    intro x X
    rcases mem_insert.mp X with rfl|X
    · exact mem_range.mpr (P.outside _ W)
    exact mem_range.mpr (P.inside _ X)
  have B (x:ℕ) (X:x∈V):c x=1:=by
    obtain ⟨E,M⟩:=P.hits x X y Y
    have D:Exact p 0 ((x:ℤ)-y):=by
      unfold Exact
      rw [←neg_sub (y:ℤ),dvd_neg,dvd_neg]
      exact E
    have K:matchAt p d 0 r ((x:ℤ)-y) (z x-z y):=by
      unfold matchAt at M ⊢
      simpa only [neg_sub,←mul_neg] using Int.ModEq.neg M
    unfold c
    rw [wt_exact _ _ (by omega:0<a+1) D,ite_eq_left K,pow_zero]
  have L:=le_trans (sum_le_sum_of_subset (f:=c) A) (load_any (d:=d) H (P.outside _ Y) R)
  rw [sum_insert I,sum_congr rfl B,sum_const,smul_eq_mul,mul_one,P.full,Nat.add_sub_cancel] at L
  change c w=0
  omega

theorem Facing.bound (P:Facing p (j+(a+1)) d r z V U) (H:Free p (j+(a+1)) n z)
    (R:r≠0) (B:Block p j (a+1) σ z g) (J:0<j)
    (X:x<p^(a+1)) (Y:σ x∈V):
    coverage p (a+1) U+load (a+1) d r g x≤p^a:=
  trade H B J R X P.outside (P.hits _ Y) (fun _ I _ K _=>P.closed H R I K)

end Torus.Pencil.Arbor.Depth.Reciprocal
