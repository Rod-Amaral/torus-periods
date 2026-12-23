import TorusFiveArborTallPatch
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

theorem Avoid.low_cost (H:Feasible p m (m+(d+h)+1) z) (M:0<m) (L:S⊆range (p^m))
    (K:Together p d z S) (B:Avoid m d z r S) (N:t<S.card):
    S.card-1+bill p m t≤Tall.budget p m h:=by
  by_cases J:r=0
  · subst r
    have Q:Safe p m d z S:=by
      have W:=B.shift
      have E:translate p d 0 z=z:=by funext u;simp [translate]
      rwa [E] at W
    exact (toll H L Q K N).trans (Nat.le_add_right _ _)
  have D:((r.val:ℕ):ZMod p)≠0:=by simpa using J
  obtain ⟨s,U⟩:=Torus.Tree.inv D m
  rw [←Nat.cast_pow] at U
  have C:=turn_cap U (pow_dvd_pow _ (Nat.le_add_right m h)) (K.rectangle H L)
  simpa only [card_univ,Fintype.card_coe] using (B.turns L K).toll (prime p) M C (t:=t) (by simpa using N)

theorem Avoid.low_ratio (H:Feasible p m (m+(d+h)+1) z) (M:0<m) (L:S⊆range (p^m))
    (K:Together p d z S) (B:Avoid m d z r S) (D:b≤m):
    (p+b*(p-1))*S.card≤p*(Tall.budget p m h+p^b):=by
  by_cases E:S.card=0
  · simp [E]
  have N:S.card-1<S.card:=by omega
  have W:=Nat.mul_le_mul_left p (B.low_cost H M L K N)
  have V:=Torus.Compression.Pivot.Majority.Rays.Fan.scale (prime p) D (S.card-1)
  have Y:S.card-1+1=S.card:=by omega
  rw [Y] at V
  nlinarith [congrArg (fun x:ℕ=>p*x) Y]

theorem levels (H:Feasible p m (m+(d+h)+1) z) (M:0<m) (L:S⊆range (p^m))
    (K:Together p d z S) (r:ZMod p) (V:Tall.budget p m h<b+bill p m b) (R:2*k+b≤S.card+1):
    Pairs (meets m d z r) S k:=by
  apply pairing (fun _=>noSelf) _ R
  intro T Y B
  by_contra! A
  exact V.not_ge (le_trans (Nat.add_le_add_right (show b≤T.card-1 by omega) _)
    (Avoid.low_cost H M (Y.trans L) (K.sub Y) A B))

end Torus.Chain.Canopy
