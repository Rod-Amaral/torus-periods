import TorusFiveArborJumpAverage
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

namespace Jump
open Torus.Chain.Divide Torus.RowGraph
variable {q C h D:ℕ} {I J:ZMod p} {w:ℕ→ℤ}

abbrev Window:=ℕ×ℕ

def Works (p m:ℕ) (z:ℕ→ℤ) (x:ℕ) (U:Window):Prop:=
  ∃d:ℕ,¬DeepAt p U.1 (m+1) d z x ∧ DeepAt p U.2 (m+1) d z x

def Windows (m:ℕ) (G:Finset Window):Prop:=
  (∀U∈G,U.2≤m) ∧ ∀U∈G,∀V∈G,U≠V → U.2≤V.1 ∨ V.2≤U.1

variable {G:Finset Window} {U:Window}

theorem Windows.tally_le (Q:Windows m G) (L:Lip p z) (X:x<p^(m+1)):
    (G.filter (Works p m z x)).card≤steps p m z x:=by
  rw [tally L X]
  have E (U:Window) (A:U∈G.filter (Works p m z x)):
      ∃j,U.1≤j ∧ j<U.2 ∧ Change p m z x j:=by
    obtain ⟨d,N,D⟩:=(mem_filter.mp A).2
    exact between N D
  choose! g P using E
  apply card_le_card_of_injOn g
  · intro U A
    obtain ⟨_,J,R⟩:=P U A
    exact mem_filter.mpr ⟨mem_range.mpr (J.trans_le (Q.1 _ (mem_filter.mp A).1)),R⟩
  intro U A V B D
  by_contra N
  obtain ⟨I,J,_⟩:=P U A
  obtain ⟨K,M,_⟩:=P V B
  have:=Q.2 U (mem_filter.mp A).1 V (mem_filter.mp B).1 N
  omega

noncomputable def exceptions (p m:ℕ) (z:ℕ→ℤ) (U:Window):Finset ℕ:=
  (range (p^(m+1))).filter fun x=>¬Works p m z x U

theorem Windows.average (Q:Windows m G) (O:2<p) (H:Feasible p (m+1) (2*(m+1)+C) z):
    G.card*p^(m+1)≤p*C*p^(m+1)+∑U∈G,(exceptions p m z U).card:=by
  have B:=(sum_le_sum (s:=range (p^(m+1))) (fun _ X=>Q.tally_le H.lip (mem_range.mp X))).trans
    (Jump.average O H)
  suffices G.card*p^(m+1)=
      (∑x∈range (p^(m+1)),(G.filter (Works p m z x)).card)+
        ∑U∈G,(exceptions p m z U).card by rw [this]; exact Nat.add_le_add_right B _
  simp only [exceptions,card_filter]
  rw [sum_comm,←sum_add_distrib]
  have D (U:Window) :
      (∑x∈range (p^(m+1)),if Works p m z x U then 1 else 0)+
      (∑x∈range (p^(m+1)),if ¬Works p m z x U then 1 else 0)=p^(m+1):=by
    rw [←sum_add_distrib]
    apply Eq.trans (b:=∑_x∈range (p^(m+1)),1)
    · apply sum_congr rfl
      intro x _
      split_ifs <;>omega
    simp
  simp only [D,sum_const,smul_eq_mul]

end Jump

end Torus.Chain.Canopy
