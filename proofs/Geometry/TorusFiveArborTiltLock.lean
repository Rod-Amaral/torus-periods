import TorusFiveArborTiltMisses
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
open Transversal Strips Paired
variable [Fact p.Prime] {W:Finset ι} {u:ℤ→ℤ} {i j l:ι}
local notation "F" => ZMod p

variable {X Y:ι→ZMod p} {q:ℕ} {x y:ℤ}

omit [Fact p.Prime] in
theorem singleHeight (f:ι→Point) (W:Finset ι) (D:ℕ) (large:5≤W.card)
    (I:(W.filter fun j=>¬(f i).2 ≡ (f j).2 [ZMOD D]).card≤2)
    (L:(W.filter fun j=>¬(f l).2 ≡ (f j).2 [ZMOD D]).card≤2):
    (f i).2 ≡ (f l).2 [ZMOD D]:=by
  by_contra N
  let G (v:ι):=W.filter fun j=>¬(f v).2 ≡ (f j).2 [ZMOD D]
  have C:W⊆G i ∪ G l:=by
    intro j h
    by_cases E:(f i).2 ≡ (f j).2 [ZMOD D]
    · exact mem_union_right _ (mem_filter.mpr ⟨h,fun a=>N (E.trans a.symm)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h,E⟩)
  have H:W.card≤2+2:=(card_le_card C).trans ((card_union_le _ _).trans (Nat.add_le_add I L))
  omega

/-- A single exceptional set of at most two sections works in the
    entire column class, regardless of how many columns are present. -/
theorem Curves.lock (hq:q.Prime) (big:5≤p) (co:(q^a).Coprime p)
    (C:Curves (q^a) f V X Y) (d:ℕ) (hd:d≤a)
    (N:(pick (q^a) (fun _=>x) f V).Nonempty):
    ∃g:F→F,g∈quadratics p ∧
      ((∀i∈V,(f i).1 ≡ x [ZMOD ↑(q^d:ℕ)] → Y i=g (X i)) ∨
        ∃y:ℤ,∃S:Finset F,S.card≤2 ∧
          ∀i∈V,(f i).1 ≡ x [ZMOD ↑(q^d:ℕ)] →
            (X i∉S → (f i).2 ≡ y [ZMOD ↑(q^(d+1):ℕ)]) ∧ (X i∈S → Y i=g (X i))):=by
  let A:=pick (q^a) (fun _=>x) f V
  let g:=recordAt X Y A
  have P:=C.every (Nat.pow_pos hq.pos) big co (constant _ x) N
  have G:5≤A.card:=by
    have H:=P.1.2
    rw [ZMod.card] at H
    exact big.trans H.symm.le
  let D:=q^(d+1)
  let bad (i:ι):=A.filter fun j=>¬(f i).2 ≡ (f j).2 [ZMOD D]
  have J {i:ι} (B:(f i).1 ≡ x [ZMOD ↑(q^d:ℕ)]) (j:ι) (hj:j∈A):
      (f i).1 ≡ (f j).1 [ZMOD ↑(q^d:ℕ)]:=
    B.trans (((mem_filter.mp hj).2.of_dvd
      (Int.natCast_dvd_natCast.mpr (pow_dvd_pow _ hd))).symm)
  have K {i:ι} (I:i∈V) (B:(f i).1 ≡ x [ZMOD ↑(q^d:ℕ)]) (E:Y i≠g (X i)):
      (bad i).card≤2:=C.misses hq big co (constant _ x) I (J B) E
  refine ⟨g,P.inCode,?_⟩
  by_cases all:∀i∈V,(f i).1 ≡ x [ZMOD ↑(q^d:ℕ)] → Y i=g (X i)
  · exact .inl all
  push Not at all
  obtain ⟨i,I,B,E⟩:=all
  refine .inr ⟨(f i).2,(bad i).image X,card_image_le.trans (K I B E),?_⟩
  intro l L W
  have same {j:ι} (h:j∈A) (R:X j=X l):(f l).2 ≡ (f j).2 [ZMOD D]:=
    C.frames.unique.same hq L (mem_filter.mp h).1 R.symm (J W _ h)
  constructor
  · intro h
    obtain ⟨j,hj,H⟩:=P.1.onto (X l)
    by_contra Z
    exact h (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,
      fun a=>Z ((same hj H).trans a.symm)⟩,H⟩)
  intro h
  obtain ⟨j,hj,H⟩:=mem_image.mp h
  obtain ⟨a,b⟩:=mem_filter.mp hj
  by_contra Z
  exact b ((singleHeight f A D G (K I B E) (K L W Z)).trans (same a H))

#print axioms Curves.lock

end Rigid

end Torus.Projection
