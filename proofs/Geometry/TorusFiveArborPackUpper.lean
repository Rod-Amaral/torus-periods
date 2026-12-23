import TorusFiveArborPackLower
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

theorem glueLabels (W:ι→ℕ) (H:ι→ℤ)
    (Q:∀i∈S,∀j∈S,i≠j → W i=W j →
      Branch.digit p cols i=Branch.digit p cols j ∧
        Gap p a 0 (tail p cols i,H i) (tail p cols j,H j))
    (K:∀i∈S,W i<n*p):Fits p (a+1) S cols n:=by
  let L:=fun i=>W i/p
  let Y:=fun i=>(↑(W i%p):ℤ)+p*H i
  refine ⟨L,Y,?_,?_⟩
  · have B:S.image L⊆range n:=by
      intro b h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (prime p).pos).mpr (K i hi))
    exact (card_le_card B).trans (card_range _).le
  intro i hi j hj N G
  by_cases A:W i%p=W j%p
  · have V:W i=W j:=by
      change W i/p=W j/p at G
      have E:=Nat.mod_add_div (W i) p
      rw [A,G,Nat.mod_add_div] at E
      exact E.symm
    obtain ⟨J,T⟩:=Q _ hi _ hj N V
    unfold Y
    rw [A]
    exact joinDigit T J _
  apply immediate
  intro E
  have B (x:ι):Y x≡↑(W x%p) [ZMOD p]:=by simp [Y]
  have C:=(B i).symm.trans (E.trans (B j))
  exact A ((Int.natCast_modEq_iff.mp C).eq_of_lt_of_lt
    (Nat.mod_lt _ (prime p).pos) (Nat.mod_lt _ (prime p).pos))

theorem enough (L:need p a S cols≤n):Fits p a S cols n:=by
  induction a generalizing n S cols with
  | zero=>exact zero.mpr L
  | succ a ih=>
    rw [need,ceil_iff] at L
    have B (r:ZMod p):Fits p a (child p S cols r) (tail p cols)
        (need p a (child p S cols r) (tail p cols)):=ih le_rfl
    choose J H M using B
    let V:Finset (Σ _:ZMod p, ℕ):=univ.sigma
      (fun r=>(child p S cols r).image (J r))
    let digitAt:=Branch.digit p cols
    let code:=fun i=>Sigma.mk (β:=fun _:ZMod p=>ℕ) (digitAt i) (J (digitAt i) i)
    have mem (i:ι) (I:i∈S):code i∈V:=
      mem_sigma.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨I,rfl⟩)⟩
    have size:V.card≤n*p:=by
      unfold V
      rw [card_sigma]
      exact (sum_le_sum (fun r _=>(M r).1)).trans L
    obtain ⟨e,A,G⟩:=rank V
    apply glueLabels (fun i=>e (code i)) (fun i=>H (digitAt i) i) _
      (fun i hi=>(A _ (mem i hi)).trans_le size)
    intro i hi j hj N Q
    have C:code i=code j:=G (mem i hi) (mem j hj) Q
    have T:digitAt i=digitAt j:=congrArg Sigma.fst C
    have R:J (digitAt i) i=J (digitAt j) j:=
      congrArg (fun w:Σ _:ZMod p, ℕ=>w.2) C
    refine ⟨T,?_⟩
    simp only [T] at R ⊢
    exact (M (digitAt j)).2 _ (mem_filter.mpr ⟨hi,T⟩) _ (mem_filter.mpr ⟨hj,rfl⟩) N R

theorem packed_iff :Fits p a S cols n ↔ need p a S cols≤n:=by
  constructor
  · rintro ⟨F,H,I,G⟩
    exact G.lower.trans I
  exact enough

#print axioms packed_iff

end Packing

end Torus.Compression
