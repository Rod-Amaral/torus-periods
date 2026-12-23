import TorusFiveArborAheadOutside
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q a b k d m n r s j l : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "Q" => ZMod (q^a)
variable {S:Finset (XY p)}
variable {V U:Finset I}

omit [Fintype I] in
theorem next_fixed {i j:I} (E:(f i).2 ≡ (f j).2 [ZMOD (q^b:ℕ)])
    (T:step q f (q^b:ℕ) i=step q f (q^b:ℕ) j) :
    (f i).2 ≡ (f j).2 [ZMOD (q^(b+1):ℕ)] := by
  let z:ℤ:=↑(q^b:ℕ)
  have e : (f i).2/z ≡ (f j).2/z [ZMOD q] := (ZMod.intCast_eq_intCast_iff _ _ _).mp T
  have Y := (e.mul_left' (c:=z)).add_left ((f i).2%z)
  rw [Int.emod_add_mul_ediv, show (f i).2%z=(f j).2%z from E, Int.emod_add_mul_ediv] at Y
  rw [pow_succ,Nat.cast_mul]
  exact Y

variable [Fact q.Prime] (ha:0<a) (h:Multi (q^a) n p d f)
    {x:ZMod (q^a)} (full:scene p f x⊆S) {i:I} (ext:projection p f i∉S)
include ha h full ext

theorem Dense.advance (w:Dense (q^a) p l f S U) (same:Fixed f U (q^b:ℕ))
    (wide:l+2*(q^a*(2*l+4)) < p+1) :
    ∃ V:Finset I, Dense (q^a) p (nextLoss (q^a) l) f S V ∧ Fixed f V (q^(b+1):ℕ):=by
  let z:ℤ:=↑(q^b:ℕ)
  let Y:=apart U f S q z i
  have size:Y.card≤q^a*(2*l+4):=w.too_few (q:=q) (a:=a) (z:=z) (i:=i) ha h same ext
  have agree (j:I) (hj:j∈U \ Y):step q f z j=step q f z i:=by
    obtain ⟨W,N⟩:=mem_sdiff.mp hj
    by_cases K:projection p f j∈S
    · exact Classical.byContradiction fun g=>N (mem_filter.mpr ⟨W,K,g⟩)
    exact w.outside (q:=q) (a:=a) (z:=z) (x:=x) (i:=j) (j:=i) ha h same full wide K ext
  refine ⟨U \ Y,⟨w.anchor,?_,?_⟩,?_⟩
  · intro j u
    exact mem_sdiff.mpr ⟨w.out j u,fun y=>u (mem_filter.mp y).2.1⟩
  · have :=card_sdiff_add_card_inter U Y
    have :=card_le_card (inter_subset_right (s₁:=U) (s₂:=Y))
    have :=w.many
    unfold nextLoss
    omega
  intro j hj l hl
  exact next_fixed (f:=f) (b:=b) (q:=q) (i:=j) (j:=l) (same j (mem_sdiff.mp hj).1 l (mem_sdiff.mp hl).1)
    ((agree j hj).trans (agree l hl).symm)
#print axioms Dense.advance
end Torus.Near
