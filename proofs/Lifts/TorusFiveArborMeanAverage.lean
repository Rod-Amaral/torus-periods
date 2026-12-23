import TorusFiveArborMeanFit
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

open Torus.Decomposition
variable {F G:ℕ→ZMod p} {C₁ C₂ C₃:ZMod p}

def coherent (p a d:ℕ) (z:ℕ→ℤ) (F:ℕ→ZMod p):Prop:=
  ∀x<p^(a+1),∀y<p^(a+1),Bundle p a d z x y → F x=F y

noncomputable def avg (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (F:ℕ→ZMod p) (x:ℕ):ZMod p:=
  (∑i∈members p a d z x,F i)/(members p a d z x).card

omit [Fact p.Prime] in
theorem same_set (B:Bundle p a d z x y):members p a d z x=members p a d z y:=by
  ext i
  rw [member,member]
  exact ⟨fun ⟨X,V⟩=>⟨X,B.past V⟩,fun ⟨X,V⟩=>⟨X,B.reverse.past V⟩⟩

theorem avg_constant (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (F:ℕ→ZMod p):
    coherent p a d z (avg p a d z F):=by
  intro i X j Y B
  rw [avg,avg,same_set B]

omit [Fact p.Prime] in
theorem own (X:x<p^(a+1)) (d:ℕ) (z:ℕ→ℤ):x∈members p a d z x:=member.mpr ⟨X,self _ _ _ _ _⟩

omit [Fact p.Prime] in
theorem size (Q:Small p a d z) (X:x<p^(a+1)):
    1≤(members p a d z x).card ∧ (members p a d z x).card≤2:=by
  refine ⟨card_pos.mpr ⟨x,own X _ _⟩,?_⟩
  by_cases H:∃y∈members p a d z x,x≠y
  · obtain ⟨y,Y,I⟩:=H
    have B:members p a d z x⊆{x,y}:=by
      intro o O
      by_cases J:x=o
      · exact mem_insert.mpr (.inl J.symm)
      have V:=Q _ X _ (member.mp Y).1 _ (member.mp O).1 I J (member.mp Y).2 (member.mp O).2
      simp only [mem_insert,mem_singleton,V,or_true]
    exact (card_le_card B).trans (by simp [I])
  have B:members p a d z x⊆{x}:=fun i I=>mem_singleton.mpr
    (not_not.mp (fun J=>H ⟨_,I,Ne.symm J⟩))
  exact (card_le_card B).trans (by simp)

theorem split_digit (P:Low p a d z w) (X:x<p^(a+1)) (S:ℤ):
    digit p a d w S x=digit p a d z S x-Digit.last p a d z x+Digit.last p a d w x:=by
  obtain ⟨R,H⟩:=Int.modEq_iff_dvd.mp (P x X).symm
  have K:(p:ℤ)^(a+d)≠0:=pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero)
  rw [digit,Digit.last,Digit.last,digit,
    Digit.delta (X:=z x) (Y:=w x) (R:=R) (by linear_combination H) K,
    Digit.delta (X:=offset p d z S x) (Y:=offset p d w S x) (R:=R)
      (by unfold offset;linear_combination H) K]
  ring

noncomputable def bias (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (S:ℤ) (x:ℕ):ZMod p:=
  avg p a d z (fun i=>digit p a d z S i-Digit.last p a d z i) x

theorem projection (P:Low p a d z w) (x:ℕ) (S:ℤ):
    avg p a d z (digit p a d w S) x=
      bias p a d z S x+avg p a d z (Digit.last p a d w) x:=by
  unfold bias avg
  rw [←add_div,←sum_add_distrib]
  exact congrArg (· / ((members p a d z x).card:ZMod p))
    (sum_congr rfl fun _ I=>split_digit P (member.mp I).1 S)

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune
