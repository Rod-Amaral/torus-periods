import TorusFiveArborViewPatch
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

noncomputable def members (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):Finset ℕ:=
  (range (p^(a+1))).filter fun y=>Bundle p a d z x y

noncomputable def changedAt (p a d:ℕ) (z w:ℕ→ℤ) (x:ℕ):Finset ℕ:=
  (members p a d z x).filter fun y=>¬z y≡w y [ZMOD (p:ℤ)^(a+1+d)]

noncomputable def views (p a d:ℕ) [Fact p.Prime] (z:ℕ→ℤ) (x:ℕ):Finset (ZMod p):=
  univ.filter fun q=>∃S:ℤ,Active p a d z x S ∧ (S:ZMod p)=q

omit [Fact p.Prime] in
theorem member : y∈members p a d z x ↔ y<p^(a+1) ∧ Bundle p a d z x y:=by
  simp only [members,mem_filter,mem_range]

omit [Fact p.Prime] in
theorem changed_iff : y∈changedAt p a d z w x ↔
    (y<p^(a+1) ∧ Bundle p a d z x y) ∧ ¬z y≡w y [ZMOD (p:ℤ)^(a+1+d)]:=by
  simp only [changedAt,mem_filter,member]

theorem Echo.unique (A:Echo p a d z w x S u) (B:Echo p a d z w x R u)
    (X:x<p^(a+1)) (I:x≠u): (S:ZMod p)=(R:ZMod p):=by
  have E:=exact_at X A.1 I A.2.1.1
  have K:=Int.modEq_iff_dvd.mp (A.2.2.symm.trans B.2.2)
  rw [←sub_mul,←mul_sub,show a+1+d=d+1+a by omega] at K
  have D:=remove E K
  rw [pow_succ,Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at D
  exact (ZMod.intCast_eq_intCast_iff ..).mpr (Int.modEq_iff_dvd.mpr D)

omit [Fact p.Prime] in
theorem Echo.distinct (A:Echo p a d z w x S u) (G:¬z x≡w x [ZMOD (p:ℤ)^(a+1+d)]):x≠u:=by
  rintro rfl
  have U:=A.2.2
  rw [sub_self,mul_zero,Int.modEq_zero_iff_dvd] at U
  exact G (Int.modEq_iff_dvd.mpr (by rw [←neg_sub];exact dvd_neg.mpr U))

omit [Fact p.Prime] in
theorem Echo.changed (A:Echo p a d z w x S u) (G:¬z x≡w x [ZMOD (p:ℤ)^(a+1+d)])
    (T:Job p a d z x w) (M:Active p a d z x S):u∈(changedAt p a d z w x).erase x:=by
  have I:=A.distinct G
  refine mem_erase.mpr ⟨I.symm,changed_iff.mpr ⟨⟨A.1,A.2.1⟩,?_⟩⟩
  intro F
  exact T.avoid _ A.1 I A.2.1 S ((F.symm.sub (Int.ModEq.refl _)).trans A.2.2) M.outer

theorem count (T:Job p a d z x w) (X:x<p^(a+1)) (G:¬z x≡w x [ZMOD (p:ℤ)^(a+1+d)]):
    (views p a d z x).card<(changedAt p a d z w x).card:=by
  have K:∀q∈views p a d z x,∃S:ℤ,∃u:ℕ,(S:ZMod p)=q ∧ Active p a d z x S ∧ Echo p a d z w x S u:=by
    intro q M
    obtain ⟨S,A,B⟩:=(mem_filter.mp M).2
    obtain ⟨u,F⟩:=T.trace S A
    exact ⟨S,u,B,A,F⟩
  choose! f g U V W using K
  have C:x∈changedAt p a d z w x:=changed_iff.mpr ⟨⟨X,self _ _ _ _ _⟩,G⟩
  apply lt_of_le_of_lt _ (card_erase_lt_of_mem C)
  apply card_le_card_of_injOn g (fun q Q=>(W q Q).changed G T (V q Q))
  intro i I j J E
  have A:=W i I
  have B:=W j J
  rw [←U i I,←U j J]
  rw [E] at A
  exact A.unique B X (B.distinct G)

theorem rigid (T:Job p a d z x w) (X:x<p^(a+1))
    (M:(members p a d z x).card≤(views p a d z x).card):
    z x≡w x [ZMOD (p:ℤ)^(a+1+d)]:=by
  by_contra G
  exact (count T X G).not_ge (le_trans (card_le_card (filter_subset _ _)) M)

end View

end Switch

end Torus.Compression.Repair.Prune
