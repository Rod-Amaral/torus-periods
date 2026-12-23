import TorusFiveArborTrineResult
namespace Torus.Pencil.Arbor.Depth.Halves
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

def Heavy (k t:ℕ) (f:ℕ→F) (A:F):Prop:=
  2*groupSize 3 (k+t) f A=3^(k+t)+3^k

def Light (k t:ℕ) (f:ℕ→F) (A:F):Prop:=
  2*groupSize 3 (k+t) f A+3^k=3^(k+t)

inductive Balanced (k:ℕ) (A:F):ℕ→(ℕ→F)→Prop where
  | leaf {f:ℕ→F} (e:Heavy k 0 f A ∨ Light k 0 f A):Balanced k A 0 f
  | more {t:ℕ} {f:ℕ→F} (e:Heavy k (t+1) f A ∨ Light k (t+1) f A)
    (sub:∀i:F,Balanced k A t (f ∘ put i)):Balanced k A (t+1) f

theorem Balanced.count (G:Balanced k A t f):Heavy k t f A ∨ Light k t f A:=by
  cases G with
  | leaf e=>exact e
  | more e _=>exact e

theorem Balanced.down (G:Balanced k A (t+1) f) (i:F):Balanced k A t (f ∘ put i):=by
  cases G with
  | more _ sub=>exact sub i

theorem Balanced.bound (G:Balanced k A t f):2*groupSize 3 (k+t) f A≤3^(k+t)+3^k:=by
  have K:=G.count
  rcases K with V|V
  · exact V.le
  exact ((Nat.le_add_right _ _).trans_eq V).trans (Nat.le_add_right _ _)

theorem Balanced.major (G:Balanced k A (t+1) f):∃i:F,Heavy k t (f ∘ put i) A:=by
  by_contra! R
  have D (i:F):Light k t (f ∘ put i) A:=((G.down i).count).resolve_left (R _)
  have L:=sum_congr (s₁:=univ) (s₂:=univ) (f:=fun i:F=>2*groupSize 3 (k+t) (f ∘ put i) A+3^k)
    (g:=fun _:F=>3^(k+t)) rfl (fun i _=>D i)
  rw [sum_add_distrib,←mul_sum,←sizes,sum_const,sum_const,card_univ,ZMod.card,smul_eq_mul,smul_eq_mul] at L
  have K:=G.count
  unfold Heavy Light at K
  rw [←add_assoc k t 1,pow_succ' 3 (k+t)] at K
  have :=Nat.pow_pos (by decide:0<3) (n:=k)
  omega

theorem Heavy.full (V:Heavy k 0 f A):Solid 3 k f A:=by
  intro x X
  by_contra C
  have P:0<away 3 k f A:=card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr X,C⟩⟩
  have :=away_sum 3 k f A
  unfold Heavy at V
  simp only [add_zero] at V
  omega
end Torus.Pencil.Arbor.Depth.Halves
